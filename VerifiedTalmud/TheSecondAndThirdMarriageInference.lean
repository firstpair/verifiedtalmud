import VerifiedTalmud.Catalog
/-! 64b:8. Count only prior marriages satisfying the conditions in the discussion. Formalize this local inference about a second and a third marriage. Compare successive counts in the two-case threshold model, without applying the inference to other presumptions. -/
namespace Talmud.TheSecondAndThirdMarriageInference
open Catalog

def words : List String := ["גירשה", "מותרת", "וכו':", "שני", "אין", "שלישי", "לא"]

abbrev transition68 (prior : Nat) := prior < 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["גירשה", "מותרת", "וכו':", "שני", "אין", "שלישי", "לא"]) ∧
    (transition68 1 ∧ ¬ transition68 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 3).take 4 = ["שני", "אין", "שלישי", "לא"]) ∧
    ((transition68 n ∧ ¬ transition68 (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold transition68
  omega

end Talmud.TheSecondAndThirdMarriageInference
