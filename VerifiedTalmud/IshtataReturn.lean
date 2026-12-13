import VerifiedTalmud.Catalog

namespace Talmud.IshtataReturn
open Catalog
set_option autoImplicit false

def underway (traveller : Person) (out back : Nat) :=
  traveller = «rav-yehudah-b-ishtata» ∧ 0 < out ∧ back ≤ out

theorem returned (x y : Nat) :
    underway «rav-yehudah-b-ishtata» x y ∧ x-y=0 ↔ x=y ∧ y>0 := by
  simp [underway]
  omega

theorem position_blind (f : Nat → Prop) :
    ¬∀ x y, y≤x → (underway «rav-yehudah-b-ishtata» x y ↔ f (x-y)) := by
  intro h
  have start := h 0 0 (by decide)
  have back := h 1 1 (by decide)
  simp [underway] at start back
  exact start back

end Talmud.IshtataReturn
