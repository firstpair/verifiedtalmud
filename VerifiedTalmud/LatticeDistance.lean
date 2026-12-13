import VerifiedTalmud.Catalog

namespace Talmud.LatticeDistance
open Catalog
set_option autoImplicit false

def limit (p : Person) (d : Nat) (s : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((s ∧ d≤6) ∨ (¬s ∧ d≤4))

theorem difference (d : Nat) : (limit «rabbi-shimon-b-lakish» d True ∧ ¬limit «rabbi-shimon-b-lakish» d False) ↔ d=5 ∨ d=6 := by
  unfold limit at *
  grind

theorem change (d k : Nat) (h : limit «rabbi-shimon-b-lakish» d True) (a : ¬limit «rabbi-shimon-b-lakish» d False) : (limit «rabbi-shimon-b-lakish» (d-k) False ↔ d-4≤k) ∧ d-4≤2 := by
  unfold limit at *
  grind

end Talmud.LatticeDistance
