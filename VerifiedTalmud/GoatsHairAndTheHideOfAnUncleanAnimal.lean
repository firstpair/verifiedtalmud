import VerifiedTalmud.Catalog
/-! 28b:1. The first flag marks that the more lenient material (goats’ hair, not susceptible to leprosy) still becomes impure as a tent over a corpse; the second that the other material is stricter, susceptible to leprosy. Both together give the inference. The paragraph names no one. Materials: 0 goats’ hair, 1 hide of a non-kosher animal. Goats’ hair is not susceptible to leprosy yet is impure as a tent; the hide, susceptible to leprosy, is so a fortiori. -/
namespace Talmud.GoatsHairAndTheHideOfAnUncleanAnimal
open Catalog

def words : List String := ["אתיא", "בק\"ו", "מנוצה", "של", "עזים", "שאין", "מטמא", "בנגעים", "מטמא", "באהל", "המת", "עור", "בהמה", "טמאה", "שמטמאה", "בנגעים", "אינו", "דין", "שמטמאה", "באהל", "המת"]

abbrev aFortiori (lenientHasIt stricterCase : Bool) : Bool := lenientHasIt && stricterCase
abbrev leprosy (m : Nat) : Bool := m == 1
abbrev tentImpure (m : Nat) : Bool := m == 0 || aFortiori true (leprosy m)

theorem textualCase (l s : Bool) :
    ((words.drop 2).take 9 = ["מנוצה", "של", "עזים", "שאין", "מטמא", "בנגעים", "מטמא", "באהל", "המת"]) ∧
    (aFortiori l s = true ↔ (l = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence  :
    ((words.drop 11).take 10 = ["עור", "בהמה", "טמאה", "שמטמאה", "בנגעים", "אינו", "דין", "שמטמאה", "באהל", "המת"]) ∧
    (leprosy 0 = false ∧ tentImpure 0 = true ∧ leprosy 1 = true ∧ tentImpure 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatsHairAndTheHideOfAnUncleanAnimal
