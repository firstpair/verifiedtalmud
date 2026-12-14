import VerifiedTalmud.Catalog

namespace Talmud.SharedCourtyardPayment
open Catalog
set_option autoImplicit false

def amount (p : Person) (s : Prop) (h d : Nat) := p=«rav-pappa» ∧ ((s ∧ d=h+h) ∨ (¬s ∧ d=h))

theorem multiple (s : Prop) (h d : Nat) (x : amount «rav-pappa» s h d) : h≤d ∧ d≤h+h := by
  unfold amount at *
  grind

theorem identify (s : Prop) (h d : Nat) (x : amount «rav-pappa» s h d) (k : 0<h) : (s ↔ h<d) ∧ (¬s ↔ h=d) := by
  unfold amount at *
  grind

end Talmud.SharedCourtyardPayment
