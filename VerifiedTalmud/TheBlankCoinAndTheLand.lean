import VerifiedTalmud.Catalog
/-! 31b:11, 31b:12, 31b:13. Hold redemption by the owner in view. The earlier example treats the outstanding fifth as no bar. Once principal is offered, the acceptability of its medium can still matter. Use cash only to distinguish either monetary token from land. For second tithe require a stamped coin. The blank is the unique difference within the three examples. Keep only the demand for money in this objection. Holding other conditions fixed, replacing land by a stamped coin matters when principal is supplied. No ruling about a blank for consecrated property is inferred. -/
namespace Talmud.TheBlankCoinAndTheLand
open Catalog

def paragraph11 : List String := ["ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו:", "פשיטא"]
def paragraph12 : List String := ["לא", "צריכא", "שפדאן", "ולא", "פדאן", "כהלכתן", "מעשר", "שפדאו", "על", "גב", "אסימון", "ורחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "כסף", "שיש", "עליו", "צורה"]
def paragraph13 : List String := ["הקדש", "שחיללו", "על", "גב", "קרקע", "דרחמנא", "אמר", "ונתן", "הכסף", "וקם", "לו:"]
def context31bp7 : List String := ["ובמעשר", "שני", "והקדש", "שנפדו:", "פשיטא", "לא", "צריכא", "שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "וקמ\"ל", "דאין", "החומש", "מעכב:"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13

inductive Tender where
  | stamped | blank | land
  deriving DecidableEq
open Tender
def usable (principal medium : Bool) := principal && medium
def coin (x : Tender) := x == stamped
def cash (x : Tender) := x != land

theorem attempt (m : Bool) :
    ((context31bp7.drop 7).take 7 = ["שנתן", "את", "הקרן", "ולא", "נתן", "את", "החומש"] ∧
     (words.drop 0).take 7 = ["ולא", "במעשר", "שני", "והקדש", "שלא", "נפדו:", "פשיטא"]) ∧
    (usable true m = m ∧ usable false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem form (x : Tender) :
    ((words.drop 13).take 5 = ["מעשר", "שפדאו", "על", "גב", "אסימון"] ∧
     (words.drop 25).take 4 = ["כסף", "שיש", "עליו", "צורה"]) ∧
    ((cash x = true ∧ coin x = false) ↔ x = blank) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem immovable (p : Bool) :
    ((words.drop 29).take 5 = ["הקדש", "שחיללו", "על", "גב", "קרקע"] ∧
     (words.drop 36).take 4 = ["ונתן", "הכסף", "וקם", "לו:"]) ∧
    (usable p (cash land) ≠ usable p (cash stamped) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheBlankCoinAndTheLand
