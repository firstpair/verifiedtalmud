import VerifiedTalmud.Catalog

namespace Talmud.AhabDelay
open Catalog
set_option autoImplicit false

def delay (p : Person) (u t : Nat) := p=«ahab» ∧ ((u=3 ∨ u=6) ∧ t=u+3)

theorem deduce (u t : Nat) (x : delay «ahab» u t) : (t=6 ↔ u=3) ∧ (u=6 ↔ t=9) := by
  unfold delay at *
  grind

theorem overlap (u v t w : Nat) (h : delay «ahab» u t) (k : delay «ahab» v w) (a : u<v) : t=v ∧ w=u+6 := by
  unfold delay at *
  grind

end Talmud.AhabDelay
