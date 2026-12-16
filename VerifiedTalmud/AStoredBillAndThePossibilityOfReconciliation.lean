import VerifiedTalmud.Catalog
/-! 18a:1–2. Assume later delivery after waiting for reconciliation. On a scale of calendar days, keeping the bill creates a discrepancy precisely when the delay crosses a day boundary. The answer treats advance preparation as uncommon. If the suggested precaution requires a common practice, a possible discrepancy alone cannot trigger it. -/
namespace Talmud.AStoredBillAndThePossibilityOfReconciliation
open Catalog

def paragraph1 : List String := ["ואותביה", "בכיסתיה", "דאי", "מפייסה", "תיפייס", "מאי"]
def paragraph2 : List String := ["אמר", "ליה", "לא", "מקדים", "אינש", "פורענותא", "לנפשיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev stale169 (written delivered : Nat) := written < delivered
abbrev concern169 (advance common : Bool) := advance && common

theorem textualCase (w d : Nat) :
    ((words.drop 0).take 6 = ["ואותביה", "בכיסתיה", "דאי", "מפייסה", "תיפייס", "מאי"]) ∧
    (stale169 w (w+d) ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold stale169
  omega

theorem consequence (a : Bool) :
    ((words.drop 8).take 5 = ["לא", "מקדים", "אינש", "פורענותא", "לנפשיה"]) ∧
    (concern169 a false = false ∧ concern169 a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AStoredBillAndThePossibilityOfReconciliation
