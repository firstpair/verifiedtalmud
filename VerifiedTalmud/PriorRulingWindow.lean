import VerifiedTalmud.Catalog

namespace Talmud.PriorRulingWindow
open Catalog
set_option autoImplicit false

def listen (p : Person) (t i : Nat) (s : Prop) := p=«rav-huna» ∧ (t<i ∧ s)

theorem late (t i : Nat) (x : ¬listen «rav-huna» t i True) : ¬listen «rav-huna» (t+1) i True ∧ i≤t := by
  unfold listen at *
  grind

theorem boundary (t i : Nat) (s : Prop) : (listen «rav-huna» t i s ∧ ¬listen «rav-huna» t (i-1) s) ↔ s ∧ i=t+1 := by
  unfold listen at *
  grind

end Talmud.PriorRulingWindow
