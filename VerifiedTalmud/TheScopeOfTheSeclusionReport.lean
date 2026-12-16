import VerifiedTalmud.Catalog
/-! 13a:18. The observation concerns entering seclusion with one man. The continuation on 13b adds circumstances and testimony. The claim about the companion is separate from what witnesses saw. Both values of the claim are compatible with the entry description. -/
namespace Talmud.TheScopeOfTheSeclusionReport
open Catalog

def words : List String := ["מיתיבי", "ראוה", "שנכנסה", "עם", "אחד", "לסתר"]

abbrev seen638 (entered : Bool) (companions : Nat) := entered = true ∧ companions = 1

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["ראוה", "שנכנסה", "עם", "אחד", "לסתר"]) ∧
    (seen638 true n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [seen638]

theorem consequence (claim : Bool) :
    ((words.drop 0).take 6 = ["מיתיבי", "ראוה", "שנכנסה", "עם", "אחד", "לסתר"]) ∧
    (seen638 true 1 ∧ (claim = true ∨ claim = false)) := by
  refine ⟨by decide, ?_⟩
  cases claim <;> decide

end Talmud.TheScopeOfTheSeclusionReport
