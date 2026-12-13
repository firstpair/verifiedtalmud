import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 14b:4-7. Yosef proposes measuring as the purpose of a full council departure. Abaye suggests an extension of the city. A later baraita names both.
MODEL: Test what follows from departure alone when the two proposed purposes exhaust the possibilities, separately from the later evidence.
-/
namespace Talmud.CouncilDepartureAlternative
open Catalog

def test (v : Person) (measurement extension : Prop) := v=«rav-yosef-b-chiyya» ∧ measurement ∨ v=«abaye» ∧ extension

theorem criterion (e : Prop) :
    (∀ m : Prop, test «rav-yosef-b-chiyya» m e ∨ test «abaye» m e → m) ↔ ¬e := by
  constructor
  · intro h k
    exact h False (Or.inr (by simp [test,k]))
  · simp [test,«rav-yosef-b-chiyya»,«abaye»] <;> grind

theorem boundary (m e : Prop) :
    (test «rav-yosef-b-chiyya» m e ∨ test «abaye» m e) ∧ ¬(test «rav-yosef-b-chiyya» m e ∧ test «abaye» m e) ↔ (m ↔ ¬e) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.CouncilDepartureAlternative
