import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 16a:11-13. Rav Yosef singles out secret wrongdoing. The response to the Elder’s teaching distinguishes capacity for restraint.
MODEL: Compare the broad charge with its reading restricted to a controllable inclination. No authorization follows for conduct in other cases.
-/
namespace Talmud.PrivateConductQualification
open Catalog

def test (v : Person) (wrong secret control narrow : Prop) := v=«rav-yosef-b-chiyya» ∧ wrong ∧ secret ∧ (narrow → control)

theorem criterion (w s c : Prop) :
    test «rav-yosef-b-chiyya» w s c False ∧ ¬test «rav-yosef-b-chiyya» w s c True ↔ w ∧ s ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (w s : Prop) :
    (∀ c : Prop, test «rav-yosef-b-chiyya» w s c True ↔ test «rav-yosef-b-chiyya» w s c False) ↔ ¬w ∨ ¬s := by
  constructor
  · intro h
    have z := h False
    simp [test] at z <;> grind
  · intro h c
    simp [test] <;> grind

end Talmud.PrivateConductQualification
