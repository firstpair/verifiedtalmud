import VerifiedTalmud.Catalog

namespace Talmud.GuardedPaymentGap
open Catalog
set_option autoImplicit false

def payment (p : Person) (m : Prop) (d k : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ((m ∧ k=0) ∨ (¬m ∧ k=d))

theorem ordering (d a b : Nat) (x : payment «rabbi-yehudah-b-ilai» True d a) (y : payment «rabbi-yehudah-b-ilai» False d b) : a≤b ∧ (a<b ↔ d>0) := by
  unfold payment at *
  grind

theorem contrast (m : Prop) [Decidable m] (d k : Nat) (x : payment «rabbi-yehudah-b-ilai» m d k) : (k≠(if m then 2*d else d)) ↔ (m ∧ 0<d) := by
  unfold payment at *
  grind

end Talmud.GuardedPaymentGap
