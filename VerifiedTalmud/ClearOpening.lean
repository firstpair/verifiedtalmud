import VerifiedTalmud.Catalog

namespace Talmud.ClearOpening
open Catalog
set_option autoImplicit false

/- Use a common scale of handbreadths, leaving the cubit conversion
   as a parameter. Test the initial objection, not a final dissent. -/
def opening (p : Person) (scale air : Nat) :=
  p = «rav-pappa» ∧ 10 ≤ air ∧ air ≤ 20*scale

def objection (p : Person) (scale air beam : Nat) :=
  p = «rav-shimi-b-ashi» ∧ 10 ≤ air ∧ air+beam ≤ 20*scale

theorem crossing (s a b : Nat) :
    opening «rav-pappa» s a ∧ ¬objection «rav-shimi-b-ashi» s a b ↔
      10 ≤ a ∧ a ≤ 20*s ∧ 20*s-a < b := by
  simp [opening,objection]
  omega

theorem feasible (s b : Nat) :
    (∃ a, objection «rav-shimi-b-ashi» s a b) ↔ 10+b ≤ 20*s := by
  constructor
  · rintro ⟨a,_,lo,hi⟩
    omega
  · intro h
    exact ⟨10,rfl,Nat.le_refl _,h⟩

theorem boundary_test (s b : Nat) (scale : 0 < s) :
    opening «rav-pappa» s (20*s) ∧
      (objection «rav-shimi-b-ashi» s (20*s) b ↔ b = 0) := by
  simp [opening,objection]
  omega

end Talmud.ClearOpening
