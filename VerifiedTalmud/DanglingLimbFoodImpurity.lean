import VerifiedTalmud.Catalog
/-! 127a:20. Food impurity in place. Needed. -/
namespace Talmud.DanglingLimbFoodImpurity
open Catalog

def words : List String := ["מתני׳", "האבר", "והבשר", "המדולדלין", "בבהמה", "מטמאין", "טומאת", "אוכלין", "במקומן", "וצריכין", "הכשר"]

abbrev needsPreparation4726 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["האבר", "והבשר", "המדולדלין", "בבהמה"]) ∧
    (needsPreparation4726 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["וצריכין", "הכשר"]) ∧
    (needsPreparation4726 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DanglingLimbFoodImpurity
