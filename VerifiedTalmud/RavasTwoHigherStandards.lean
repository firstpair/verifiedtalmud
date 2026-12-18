import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaOnWaterAliveInTheVessel
/-! 35a:1. Rava’s argument in 34b:13 concludes with the same designation for the vessel requirement and for the restriction on purification by contact with the ground. Let basic record satisfaction of the underlying rule. The additional condition in each application is imposed for sacred use. -/
namespace Talmud.RavasTwoHigherStandards
open Catalog

def words : List String := ["אלא", "מעלה", "הכא", "נמי", "מעלה"]

abbrev higher1696 := Talmud.RavaOnWaterAliveInTheVessel.higherStandard «rava»
abbrev passes1696 (basic sacred extra : Bool) := basic && (!higher1696 sacred || extra)
def inPassage (p : Person) : Bool := [«rava»].contains p

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אלא", "מעלה", "הכא", "נמי", "מעלה"]) ∧
    (words[1]? = some "מעלה" ∧ words[4]? = words[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b s e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["הכא", "נמי", "מעלה"]) ∧
    (passes1696 b s e ≠ b ↔ b = true ∧ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> cases e <;> decide

end Talmud.RavasTwoHigherStandards
