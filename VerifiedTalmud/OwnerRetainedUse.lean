import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 85b:10. Yehuda exempts the resident where the owner retains use of the outbuilding.
MODEL: Test obstruction from one nonparticipating resident or two independent residents. Assume occupancy and eligibility of the listed structures.
-/
namespace Talmud.OwnerRetainedUse
open Catalog

def test (v : Person) (participates ownerRight : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬participates ∧ ¬ownerRight

theorem criterion (p a r b : Prop) :
    ¬test «rabbi-yehudah-b-ilai» p a ∧ ¬test «rabbi-yehudah-b-ilai» r b ↔ (p ∨ a) ∧ (r ∨ b) := by
  simp [test] at * <;> grind

theorem boundary (p a r : Prop) :
    (test «rabbi-yehudah-b-ilai» p a ∨ test «rabbi-yehudah-b-ilai» r a) ∧ ¬test «rabbi-yehudah-b-ilai» p a ↔ p ∧ ¬r ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.OwnerRetainedUse
