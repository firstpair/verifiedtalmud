import VerifiedTalmud.Catalog

namespace Talmud.ImmersionDepth
open Catalog
set_option autoImplicit false

def depth (p : Person) (d n : Nat) (c : Prop) := p=«rav-yosef-b-chiyya» ∧ (c ∧ n≤d)

theorem extra (d n : Nat) (c : Prop) : (c ∧ ¬depth «rav-yosef-b-chiyya» d n c) ↔ c ∧ d<n := by
  unfold depth at *
  grind

theorem raise (d n h : Nat) (c : Prop) (x : c) (y : d<n) : depth «rav-yosef-b-chiyya» (d+h) n c ↔ n-d≤h := by
  unfold depth at *
  grind

end Talmud.ImmersionDepth
