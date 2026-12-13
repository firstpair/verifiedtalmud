import VerifiedTalmud.Catalog

namespace Talmud.TribunalInterval
open Catalog
set_option autoImplicit false

def harsh (p : Person) (n : Nat) (i : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (1<n ∨ (i ∧ n=1))

theorem unresolved (n : Nat) : (harsh «rabbi-elazar-b-azaryah» n True ∧ ¬harsh «rabbi-elazar-b-azaryah» n False) ↔ n=1 := by
  unfold harsh at *
  grind

theorem consistent (n : Nat) (i : Prop) (h : 2≤n) : harsh «rabbi-elazar-b-azaryah» n i ∧ harsh «rabbi-elazar-b-azaryah» n (¬i) ∧ ¬harsh «rabbi-elazar-b-azaryah» 0 i := by
  unfold harsh at *
  grind

end Talmud.TribunalInterval
