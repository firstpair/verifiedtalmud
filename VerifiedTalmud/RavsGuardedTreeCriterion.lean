import VerifiedTalmud.Catalog
/-! 79b:18. Model only the sign given by Rav. Other guards may be present or absent. Failure of this particular test leaves other possible evidence open. -/
namespace Talmud.RavsGuardedTreeCriterion
open Catalog

def words : List String := ["אמר", "רב", "כל", "שמשרתי", "עו\"ג", "שומרין", "אותה"]

abbrev identified (priestGuard _otherGuard : Bool) := priestGuard

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["כל", "שמשרתי", "עו\"ג", "שומרין", "אותה"]) ∧
    (identified true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p g : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "כל", "שמשרתי", "עו\"ג", "שומרין", "אותה"]) ∧
    (((p || g) ≠ identified p g) ↔ p = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.RavsGuardedTreeCriterion
