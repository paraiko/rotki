import datetime
import logging
import math
import urllib.parse
from collections import defaultdict
from decimal import Context, Decimal
from http import HTTPStatus
from itertools import chain
from json.decoder import JSONDecodeError
from typing import TYPE_CHECKING, Any, Final, Literal

import requests

from rotkehlchen.api.websockets.typedefs import UserMessageFeature, UserMessageRecord
from rotkehlchen.assets.converters import asset_from_bitvavo
from rotkehlchen.constants.misc import ZERO
from rotkehlchen.data_import.utils import maybe_set_transaction_extra_data
from rotkehlchen.db.settings import CachedSettings
from rotkehlchen.errors.asset import UnknownAsset
from rotkehlchen.errors.cause import FailureCause
from rotkehlchen.errors.misc import RemoteError, cause_for_status, credential_check_cause_of
from rotkehlchen.errors.serialization import DeserializationError
from rotkehlchen.exchanges.exchange import (
    ApiKeyCheck,
    ExchangeInterface,
    ExchangeQueryBalances,
    HistoryEventQueue,
)
from rotkehlchen.exchanges.utils import SignatureGeneratorMixin
from rotkehlchen.fval import FVal
from rotkehlchen.history.events.structures.asset_movement import (
    AssetMovement,
    create_asset_movement_with_fee,
)
from rotkehlchen.history.events.structures.base import HistoryEvent
from rotkehlchen.history.events.structures.swap import SwapEvent, create_swap_events_multi_fee
from rotkehlchen.history.events.structures.types import HistoryEventSubType, HistoryEventType
from rotkehlchen.history.events.utils import create_group_identifier_from_unique_id
from rotkehlchen.locations.constants import LOCATION_BITVAVO
from rotkehlchen.logging import RotkehlchenLogsAdapter
from rotkehlchen.serialization.deserialize import deserialize_fval
from rotkehlchen.types import (
    ApiKey,
    ApiSecret,
    AssetAmount,
    ExchangeAuthCredentials,
    Timestamp,
    TimestampMS,
)
from rotkehlchen.user_messages import BadData, NetworkFailure, Unsupported
from rotkehlchen.utils.misc import ts_now_in_ms, ts_sec_to_ms
from rotkehlchen.utils.mixins.cacheable import cache_response_timewise
from rotkehlchen.utils.mixins.lockable import protect_with_lock

if TYPE_CHECKING:
    from collections.abc import Sequence

    from rotkehlchen.assets.asset import AssetWithOracles
    from rotkehlchen.db.dbhandler import DBHandler
    from rotkehlchen.exchanges.data_structures import MarginPosition
    from rotkehlchen.history.events.structures.base import HistoryBaseEntry
    from rotkehlchen.user_messages import MessagesAggregator

logger = logging.getLogger(__name__)
log = RotkehlchenLogsAdapter(logger)

BITVAVO_BASE_URL: Final = 'https://api.bitvavo.com/v2'
BITVAVO_API_PATH_PREFIX: Final = '/v2'
BITVAVO_KEY_HEADER: Final = 'Bitvavo-Access-Key'
BITVAVO_TIMESTAMP_HEADER: Final = 'Bitvavo-Access-Timestamp'
BITVAVO_SIGNATURE_HEADER: Final = 'Bitvavo-Access-Signature'
HISTORY_MAX_ITEMS: Final = 100
# rotki query ranges are in whole seconds and a new range starts one second after the previous
# one ended, while Bitvavo stamps trades in milliseconds. A row landing in the last queried
# second after the query ran would fall between two ranges, so every query reaches back this
# far before its start. Rows seen twice are deduplicated through their identifiers.
HISTORY_OVERLAP_MS: Final = 2000
BitvavoEndpoint = Literal['/balance', '/account/history', '/stakingBalance']

# GET /account/history row types that exchange one asset for another. The convert types come
# from Bitvavo's Convert feature and carry the same sent, received and fee fields as trades.
TRADE_LEDGER_TYPES: Final = frozenset({'buy', 'sell', 'convert_buy', 'convert_sell'})
# Row types that credit a single amount, mapped to the rotki event type, subtype and note prefix.
REWARD_LEDGER_TYPES: Final[dict[str, tuple[HistoryEventType, HistoryEventSubType, str]]] = {
    'staking': (HistoryEventType.STAKING, HistoryEventSubType.REWARD, 'Staking reward'),
    'fixed_staking': (HistoryEventType.STAKING, HistoryEventSubType.REWARD, 'Fixed staking reward'),  # noqa: E501
    'affiliate': (HistoryEventType.RECEIVE, HistoryEventSubType.REWARD, 'Affiliate reward'),
    'rebate': (HistoryEventType.RECEIVE, HistoryEventSubType.CASHBACK, 'Fee rebate'),
    'distribution': (HistoryEventType.RECEIVE, HistoryEventSubType.AIRDROP, 'Distribution'),
}
# Row types that correct a balance in the direction of the side Bitvavo filled, mapped to the
# note prefix. A cancelled withdrawal credits back the amount of a withdrawal row that never
# left the exchange. They map to ADJUSTMENT and not to EXCHANGE_ADJUSTMENT, which is reserved
# for the asset movement matcher and is neutral for balance tracking, so it would leave the
# tracked balance uncorrected.
ADJUSTMENT_LEDGER_TYPES: Final = {
    'manually_assigned': 'Balance correction',
    'manually_assigned_bitvavo': 'Balance correction',
    'withdrawal_cancelled': 'Refund of a cancelled withdrawal',
}
# Row types that move the user's own funds into or out of this account without a blockchain
# transaction: transfers between Bitvavo accounts, and balances brought over from LiteBit.
TRANSFER_LEDGER_TYPES: Final = frozenset({'internal_transfer', 'external_transferred_funds'})
# Every decimal of up to this many significant digits survives a round trip through a binary
# double (DBL_DIG), so an amount Bitvavo meant with at most this many digits is recoverable.
DOUBLE_EXACT_DIGITS: Final = 15
# The shortest string that identifies a double never needs more significant digits than this.
DOUBLE_REPR_MAX_DIGITS: Final = 17
# How far Bitvavo's double arithmetic moves an amount from the double nearest to it, in units
# in the last place. A price times quantity product, or a sum of a few of them, stays within it.
FLOAT_NOISE_MAX_ULPS: Final = 2


def deserialize_bitvavo_timestamp(value: Any) -> TimestampMS:
    """Deserialize a Bitvavo ISO 8601 timestamp such as 2024-03-01T10:00:00.250Z.

    Trades carry milliseconds, the other ledger rows whole seconds. Both are accepted.

    May raise DeserializationError.
    """
    try:
        parsed = datetime.datetime.fromisoformat(value)
    except (ValueError, TypeError) as e:
        raise DeserializationError(f'Failed to deserialize Bitvavo timestamp from {value}') from e

    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=datetime.UTC)
    return TimestampMS((parsed - datetime.datetime(1970, 1, 1, tzinfo=datetime.UTC)) // datetime.timedelta(milliseconds=1))  # noqa: E501


def deserialize_bitvavo_amount(value: Any) -> FVal:
    """Deserialize a Bitvavo amount, without the binary floating point noise it may carry.

    Bitvavo computes amounts such as a withdrawal net of its fee in binary doubles and sends
    the shortest string of the result, so 54.91 minus a fee of 0.00072 arrives as
    54.909279999999995 instead of 54.90928. Kept verbatim, such amounts leave dust that
    turns a balance negative when the asset is spent in full.

    A noisy string has 16 or 17 significant digits and lies within a couple of units in the
    last place of the double of its rounding to 15 digits, which is the amount Bitvavo meant.
    Rounding every longer amount to 15 digits would not do: the exact product of a price with
    7 decimals and a quantity with 8 often has 16 or more digits, and a double can carry many
    of them exactly. Such an amount usually lies farther than that from its 15 digit rounding,
    so it is kept as sent. An amount meant with 16 or 17 digits cannot be told from float
    noise this way, which is why trades use deserialize_bitvavo_quote_amount for the quote side.

    May raise DeserializationError.
    """
    amount = deserialize_fval(value)
    digits = len(amount.num.normalize().as_tuple().digits)
    if digits <= DOUBLE_EXACT_DIGITS or digits > DOUBLE_REPR_MAX_DIGITS:
        return amount

    rounded = Context(prec=DOUBLE_EXACT_DIGITS).plus(amount.num)
    double = float(amount.num)
    if abs(float(rounded) - double) > FLOAT_NOISE_MAX_ULPS * math.ulp(double):
        return amount

    return FVal(rounded.normalize())


def deserialize_bitvavo_quote_amount(value: Any, price: Any, base_amount: FVal) -> FVal:
    """Deserialize the quote currency amount of a Bitvavo trade.

    Bitvavo computes it as the price times the base amount in a binary double, so a buy of
    0.05032583 BTC at 29140 EUR arrives as 1466.4946862000002 EUR. When the double of the sent
    string lies within FLOAT_NOISE_MAX_ULPS of the exact product, that product is the amount
    meant. This recovers noisy amounts meant with 16 or 17 digits, which
    deserialize_bitvavo_amount has to keep, and keeps exact amounts of that length which it
    would round. Without a price, or farther from the product, the amount goes through
    deserialize_bitvavo_amount.

    May raise DeserializationError.
    """
    if price is not None:
        product = deserialize_fval(price).num * base_amount.num
        double = float(deserialize_fval(value).num)
        if abs(Decimal(double) - product) <= FLOAT_NOISE_MAX_ULPS * Decimal(math.ulp(double)):
            return FVal(product.normalize())

    return deserialize_bitvavo_amount(value)


class Bitvavo(ExchangeInterface, SignatureGeneratorMixin):
    """Bitvavo exchange API docs: https://docs.bitvavo.com/docs/rest-api/introduction/

    Authenticated requests carry the API key, a millisecond timestamp and an HMAC-SHA256
    signature of ``timestamp + method + path + body`` in the request headers, where the
    path includes the ``/v2`` prefix and the query string, and the body is empty for GET.

    The "Read-only" key permission is enough. Bitvavo's dedicated order and trade endpoints
    additionally need "Trade digital assets", but the account history ledger used here
    returns trades to a Read-only key.

    History comes from GET /account/history, a single paginated ledger of trades, deposits,
    withdrawals, rewards and corrections, which makes the separate trade, deposit and
    withdrawal history endpoints unnecessary. Without an explicit date range it returns only
    the last 30 days, contrary to its documentation, so a range is always sent.
    """

    def __init__(
            self,
            name: str,
            api_key: ApiKey,
            secret: ApiSecret,
            database: DBHandler,
            msg_aggregator: MessagesAggregator,
    ):
        super().__init__(
            name=name,
            location=LOCATION_BITVAVO,
            api_key=api_key,
            secret=secret,
            database=database,
            msg_aggregator=msg_aggregator,
        )
        self.base_uri = BITVAVO_BASE_URL
        self.session.headers.update({BITVAVO_KEY_HEADER: self.api_key})
        self.reported_unhandled_ledger_types: set[str] = set()

    def edit_exchange_credentials(self, credentials: ExchangeAuthCredentials) -> bool:
        changed = super().edit_exchange_credentials(credentials)
        if changed is True:
            self.session.headers.update({BITVAVO_KEY_HEADER: self.api_key})

        return changed

    def first_connection(self) -> None:
        self.first_connection_made = True

    def _generate_signature(
            self,
            method: Literal['GET', 'POST'],
            request_path: str,
            timestamp: str,
            body: str = '',
    ) -> str:
        return self.generate_hmac_signature(message=f'{timestamp}{method}{request_path}{body}')

    def _api_query(
            self,
            endpoint: BitvavoEndpoint,
            options: dict[str, Any] | None = None,
    ) -> list[dict[str, Any]] | dict[str, Any]:
        """Request a Bitvavo API endpoint and return the decoded JSON body.

        Bitvavo answers errors with a non-2xx status and a body of the form
        ``{"errorCode": 305, "error": "Your API key is not active."}``.

        May raise RemoteError.
        """
        options = options or {}
        request_path = f'{BITVAVO_API_PATH_PREFIX}{endpoint}'
        if len(query_string := urllib.parse.urlencode(options)) != 0:
            request_path = f'{request_path}?{query_string}'

        request_url = f'{self.base_uri}{endpoint}'
        log.debug('Bitvavo API request', request_url=request_url, options=options)
        try:
            response = self.session.get(
                url=request_url,
                params=options,
                headers={  # the api key is always present in the session headers
                    BITVAVO_TIMESTAMP_HEADER: (timestamp := str(ts_now_in_ms())),
                    BITVAVO_SIGNATURE_HEADER: self._generate_signature(
                        method='GET',
                        request_path=request_path,
                        timestamp=timestamp,
                    ),
                },
                timeout=CachedSettings().get_timeout_tuple(),
            )
        except requests.exceptions.RequestException as e:
            raise RemoteError(
                f'Bitvavo request at {request_url} connection error: {e!s}.',
                cause=FailureCause.NETWORK,
            ) from e

        if response.status_code == HTTPStatus.TOO_MANY_REQUESTS:
            raise RemoteError(
                f'Bitvavo request at {request_url} failed due to rate limiting. '
                f'Bitvavo blocks the key or IP for a minute after the weight limit is exceeded.',
                cause=FailureCause.RATE_LIMITED,
            )

        try:
            response_data = response.json()
        except JSONDecodeError as e:
            raise RemoteError(
                f'Bitvavo request at {request_url} returned invalid JSON with '
                f'HTTP status {response.status_code}: {response.text}',
                cause=FailureCause.BAD_DATA,
            ) from e

        if response.status_code != HTTPStatus.OK:
            if isinstance(response_data, dict) and 'errorCode' in response_data:
                raise RemoteError(
                    f'Bitvavo request at {request_url} failed with error code '
                    f'{response_data["errorCode"]}: {response_data.get("error")}',
                    cause=cause_for_status(response.status_code),
                )
            raise RemoteError(
                f'Bitvavo request at {request_url} responded with HTTP status '
                f'{response.status_code}: {response.text}',
                cause=cause_for_status(response.status_code),
            )

        return response_data

    def validate_api_key(self) -> ApiKeyCheck:
        """Validates that the Bitvavo API key can read both endpoints the balance query needs.

        query_balances() fails when either of them fails, so a key that can read only one
        must be refused at setup instead of being accepted and then never showing a balance.
        """
        try:
            self._api_query(endpoint='/balance')
            self._api_query(endpoint='/stakingBalance')
        except RemoteError as e:
            return ApiKeyCheck(False, str(e), credential_check_cause_of(e))
        return ApiKeyCheck(True)

    @protect_with_lock()
    @cache_response_timewise()
    def query_balances(self, **kwargs: Any) -> ExchangeQueryBalances:
        """Query the balances of the account, tradeable and locked.

        GET /balance splits each tradeable balance into what is free (``available``) and
        what is reserved by open orders (``inOrder``). GET /stakingBalance reports the
        ``amount`` locked in Fixed Staking, which /balance leaves out because it cannot be
        traded. All three belong to the user, so they are summed per asset.

        A failure of either query fails the whole balance query, so that a temporarily
        unreachable staking endpoint cannot make the locked assets silently disappear
        from the user's net worth.
        """
        try:
            balances = self._api_query(endpoint='/balance')
            staked = self._api_query(endpoint='/stakingBalance')
        except RemoteError as e:
            log.error('Failed to query Bitvavo balances due to %s', e)
            return ExchangeQueryBalances(
                None,
                f'Failed to query Bitvavo balances due to a remote error: {e!s}',
                e.cause,
            )

        if not isinstance(balances, list) or not isinstance(staked, list):
            msg = f'Bitvavo balance query returned unexpected data: {balances} {staked}'
            log.error(msg)
            return ExchangeQueryBalances(None, msg, FailureCause.BAD_DATA)

        amounts: defaultdict[AssetWithOracles, FVal] = defaultdict(FVal)
        for balance, amount_keys in chain(
                ((entry, ('available', 'inOrder')) for entry in balances),
                ((entry, ('amount',)) for entry in staked),
        ):
            try:
                if not isinstance(balance, dict):
                    raise DeserializationError(f'Unexpected Bitvavo balance entry {balance}')

                if (amount := sum(
                    (deserialize_bitvavo_amount(balance[key]) for key in amount_keys),
                    start=ZERO,
                )) == ZERO:
                    continue

                asset = asset_from_bitvavo(balance['symbol'])
            except (DeserializationError, KeyError) as e:
                log.error('Failed to deserialize Bitvavo balance %s. %s', balance, e)
                self.add_classified_error(
                    'Failed to deserialize a Bitvavo balance entry. '
                    'Check logs for details. Ignoring it.',
                    BadData(record=UserMessageRecord.BALANCE, error=str(e)),
                )
                continue
            except UnknownAsset as e:
                self.send_unknown_asset_message(
                    asset_identifier=e.identifier,
                    details='balance query',
                )
                continue

            amounts[asset] += amount

        return ExchangeQueryBalances(dict(self.balances_from_amounts(amounts)), '')

    @staticmethod
    def _ledger_fee(entry: dict[str, Any]) -> AssetAmount | None:
        """Return the fee of a ledger row, or None when the row has no fee.

        Fiat deposits carry a zero fee and some withdrawals omit the fee fields entirely.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        if (
                (fees_amount := entry.get('feesAmount')) is None or
                (fee_amount := deserialize_bitvavo_amount(fees_amount)) == ZERO
        ):
            return None
        return AssetAmount(asset=asset_from_bitvavo(entry['feesCurrency']), amount=fee_amount)

    def _deserialize_trade(self, entry: dict[str, Any]) -> list[SwapEvent]:
        """Deserialize a buy or sell ledger row into swap events.

        The sent and received amounts are gross: the fee is charged on top of them in the
        quote currency, so it becomes a separate fee event. The side in the price currency is
        the quote: sent for a buy, received for a sell.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        sent_amount = deserialize_bitvavo_amount(entry['sentAmount'])
        received_amount = deserialize_bitvavo_amount(entry['receivedAmount'])
        if (price_currency := entry.get('priceCurrency')) == entry['sentCurrency']:
            sent_amount = deserialize_bitvavo_quote_amount(
                value=entry['sentAmount'],
                price=entry.get('priceAmount'),
                base_amount=received_amount,
            )
        elif price_currency == entry['receivedCurrency']:
            received_amount = deserialize_bitvavo_quote_amount(
                value=entry['receivedAmount'],
                price=entry.get('priceAmount'),
                base_amount=sent_amount,
            )

        return create_swap_events_multi_fee(
            timestamp=deserialize_bitvavo_timestamp(entry['executedAt']),
            location=self.location,
            spend=AssetAmount(asset=asset_from_bitvavo(entry['sentCurrency']), amount=sent_amount),
            receive=AssetAmount(
                asset=asset_from_bitvavo(entry['receivedCurrency']),
                amount=received_amount,
            ),
            fees=[(fee, None, None)] if (fee := self._ledger_fee(entry)) is not None else None,
            location_label=self.name,
            group_identifier=create_group_identifier_from_unique_id(
                location=self.location,
                unique_id=entry['transactionId'],
            ),
        )

    def _deserialize_asset_movement(
            self,
            entry: dict[str, Any],
            is_deposit: bool,
    ) -> list[AssetMovement]:
        """Deserialize a deposit, withdrawal or transfer ledger row into asset movement events.

        Deposits carry the received side, withdrawals the sent side net of the fee. Crypto
        withdrawals carry the destination address, fiat movements a masked IBAN.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        side = 'received' if is_deposit else 'sent'
        return create_asset_movement_with_fee(
            timestamp=deserialize_bitvavo_timestamp(entry['executedAt']),
            location=self.location,
            location_label=self.name,
            event_subtype=(
                HistoryEventSubType.RECEIVE if is_deposit else HistoryEventSubType.SPEND
            ),
            asset=asset_from_bitvavo(entry[f'{side}Currency']),
            amount=deserialize_bitvavo_amount(entry[f'{side}Amount']),
            fee=self._ledger_fee(entry),
            unique_id=entry['transactionId'],
            extra_data=maybe_set_transaction_extra_data(
                address=entry.get('address'),
                transaction_id=None,
            ),
        )

    def _deserialize_single_event(
            self,
            entry: dict[str, Any],
            event_type: HistoryEventType,
            event_subtype: HistoryEventSubType,
            notes_prefix: str,
            side: Literal['received', 'sent'],
    ) -> HistoryEvent:
        """Deserialize a ledger row that moves a single amount in one direction.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        amount = deserialize_bitvavo_amount(entry[f'{side}Amount'])
        symbol = entry[f'{side}Currency']
        return HistoryEvent(
            group_identifier=create_group_identifier_from_unique_id(
                location=self.location,
                unique_id=entry['transactionId'],
            ),
            sequence_index=0,
            timestamp=deserialize_bitvavo_timestamp(entry['executedAt']),
            location=self.location,
            location_label=self.name,
            asset=asset_from_bitvavo(symbol),
            amount=amount,
            event_type=event_type,
            event_subtype=event_subtype,
            notes=f'{notes_prefix} of {amount} {symbol} at Bitvavo',
        )

    @staticmethod
    def _filled_side(entry: dict[str, Any]) -> Literal['received', 'sent']:
        """Return the side of a single sided row: received when it credits, sent otherwise."""
        return 'received' if entry.get('receivedAmount') is not None else 'sent'

    def _deserialize_unhandled_entry(
            self,
            entry: dict[str, Any],
            ledger_type: str,
    ) -> list[HistoryEvent]:
        """Keep a row of a type rotki does not map as informational events, one per side.

        Informational events leave balances and accounting untouched, but the row stays
        visible and the user can edit it into the right type. That is why a range holding
        such rows can still be recorded as queried: no data is lost. The raw type is kept
        in the notes, so a later mapping can find and convert these events.

        Each such type is reported to the user once. Repeated warnings fold into one
        notification that shows only the newest text, so the warning names every type seen
        so far.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        events: list[HistoryEvent] = []
        for side in ('sent', 'received'):
            if entry.get(f'{side}Amount') is None:
                continue

            amount = deserialize_bitvavo_amount(entry[f'{side}Amount'])
            symbol = entry[f'{side}Currency']
            events.append(HistoryEvent(
                group_identifier=create_group_identifier_from_unique_id(
                    location=self.location,
                    unique_id=entry['transactionId'],
                ),
                sequence_index=len(events),
                timestamp=deserialize_bitvavo_timestamp(entry['executedAt']),
                location=self.location,
                location_label=self.name,
                asset=asset_from_bitvavo(symbol),
                amount=amount,
                event_type=HistoryEventType.INFORMATIONAL,
                event_subtype=HistoryEventSubType.NONE,
                notes=f'Bitvavo {ledger_type} entry that {side} {amount} {symbol}',
            ))

        if len(events) == 0:
            raise DeserializationError(f'Bitvavo {ledger_type} entry has no amount')

        if ledger_type not in self.reported_unhandled_ledger_types:
            self.reported_unhandled_ledger_types.add(ledger_type)
            log.warning('Unhandled Bitvavo ledger type %s in entry %s', ledger_type, entry)
            self.add_classified_warning(
                f'Imported Bitvavo history entries of type '
                f'{", ".join(sorted(self.reported_unhandled_ledger_types))} as informational '
                f'events, since rotki does not handle them yet. They do not count in balances '
                f'or accounting until edited. Check logs for details and report it to rotki.',
                Unsupported(feature=UserMessageFeature.LEDGER_ENTRY_TYPE),
            )

        return events

    def _deserialize_ledger_entry(self, entry: Any) -> Sequence[HistoryBaseEntry]:
        """Turn one GET /account/history row into rotki history events.

        Rows of a type that is not mapped are kept as informational events, so that none is
        dropped. See _deserialize_unhandled_entry.

        May raise DeserializationError, KeyError, UnknownAsset.
        """
        if not isinstance(entry, dict) or not isinstance(ledger_type := entry.get('type'), str):
            raise DeserializationError(f'Unexpected Bitvavo history entry {entry}')

        if ledger_type in TRADE_LEDGER_TYPES:
            return self._deserialize_trade(entry)
        if ledger_type in ('deposit', 'withdrawal'):
            return self._deserialize_asset_movement(entry, is_deposit=ledger_type == 'deposit')
        if ledger_type in TRANSFER_LEDGER_TYPES:
            return self._deserialize_asset_movement(
                entry=entry,
                is_deposit=self._filled_side(entry) == 'received',
            )
        if (reward := REWARD_LEDGER_TYPES.get(ledger_type)) is not None:
            return [self._deserialize_single_event(entry, *reward, side='received')]
        if (notes_prefix := ADJUSTMENT_LEDGER_TYPES.get(ledger_type)) is not None:
            return [self._deserialize_single_event(
                entry=entry,
                event_type=HistoryEventType.ADJUSTMENT,
                event_subtype=(
                    HistoryEventSubType.RECEIVE
                    if (side := self._filled_side(entry)) == 'received'
                    else HistoryEventSubType.SPEND
                ),
                notes_prefix=notes_prefix,
                side=side,
            )]
        return self._deserialize_unhandled_entry(entry=entry, ledger_type=ledger_type)

    def _query_ledger(
            self,
            start_ts: Timestamp,
            end_ts: Timestamp,
            event_queue: HistoryEventQueue | None = None,
    ) -> list[HistoryBaseEntry]:
        """Walk the pages of GET /account/history for the given range.

        With an event queue each page is persisted as soon as it is deserialized and the
        returned list stays empty. Without one all events are returned.

        May raise RemoteError.
        """
        events: list[HistoryBaseEntry] = []
        options = {
            'fromDate': max(0, ts_sec_to_ms(start_ts) - HISTORY_OVERLAP_MS),
            'toDate': ts_sec_to_ms(end_ts),
            'maxItems': HISTORY_MAX_ITEMS,
        }
        page = 1
        while True:
            try:
                response = self._api_query(
                    endpoint='/account/history',
                    options=options | {'page': page},
                )
            except RemoteError as e:
                log.error('Bitvavo history query failed due to a remote error: %s', e)
                self.add_classified_error(
                    f'Got remote error while querying Bitvavo history: {e!s}',
                    NetworkFailure(record=UserMessageRecord.HISTORY_EVENT, error=str(e)),
                )
                raise

            if (
                    not isinstance(response, dict) or
                    not isinstance(items := response.get('items'), list)
            ):
                msg = f'Bitvavo history query returned unexpected data: {response}'
                log.error(msg)
                self.add_classified_error(
                    f'{msg}. Check logs for details.',
                    BadData(record=UserMessageRecord.HISTORY_EVENT, error=msg),
                )
                raise RemoteError(msg, cause=FailureCause.BAD_DATA)

            page_events: list[HistoryBaseEntry] = []
            for entry in items:
                try:
                    page_events.extend(self._deserialize_ledger_entry(entry))
                except (DeserializationError, KeyError) as e:
                    msg = f'Missing key {e}' if isinstance(e, KeyError) else str(e)
                    log.error('Failed to deserialize Bitvavo history entry %s: %s', entry, msg)
                    self.add_classified_error(
                        f'Failed to deserialize a Bitvavo history entry: {msg}. '
                        f'Check logs for details. Ignoring it.',
                        BadData(record=UserMessageRecord.HISTORY_EVENT, error=msg),
                    )
                except UnknownAsset as e:
                    self.send_unknown_asset_message(
                        asset_identifier=e.identifier,
                        details='history query',
                    )

            if event_queue is None:
                events.extend(page_events)
            else:
                event_queue.events.extend(page_events)
                event_queue.flush()

            if isinstance(total_pages := response.get('totalPages'), int):
                is_last_page = page >= total_pages
            else:  # without a usable page count only a page that is not full ends the walk
                is_last_page = len(items) < HISTORY_MAX_ITEMS

            if len(items) == 0 or is_last_page:
                break

            page += 1

        return events

    def query_online_history_events(
            self,
            start_ts: Timestamp,
            end_ts: Timestamp,
            force_refresh: bool = False,
            event_queue: HistoryEventQueue | None = None,
    ) -> tuple[Sequence[HistoryBaseEntry], Timestamp]:
        return self._query_ledger(
            start_ts=start_ts,
            end_ts=end_ts,
            event_queue=event_queue,
        ), end_ts

    def query_online_history_events_into_queue(
            self,
            start_ts: Timestamp,
            end_ts: Timestamp,
            event_queue: HistoryEventQueue,
    ) -> Timestamp:
        events, actual_end_ts = self.query_online_history_events(
            start_ts=start_ts,
            end_ts=end_ts,
            event_queue=event_queue,
        )
        event_queue.events.extend(events)
        return actual_end_ts

    def query_online_margin_history(
            self,
            start_ts: Timestamp,  # pylint: disable=unused-argument
            end_ts: Timestamp,  # pylint: disable=unused-argument
    ) -> list[MarginPosition]:
        """Bitvavo margin trading is not exposed over its API yet."""
        return []
