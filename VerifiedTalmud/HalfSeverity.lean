import VerifiedTalmud.Catalog

namespace Talmud.HalfSeverity
open Catalog
set_option autoImplicit false

def torahBar (p : Person) (n t : Nat) := 0<n ∧ (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish» ∧ t≤n)

theorem gap (n t : Nat) : (torahBar «rabbi-yochanan-b-napacha» n t ∧ ¬torahBar «rabbi-shimon-b-lakish» n t) ↔ 0<n ∧ n<t := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold torahBar at *
  grind

theorem aggregate (n t : Nat) (h : torahBar «rabbi-yochanan-b-napacha» n t) (_x : ¬torahBar «rabbi-shimon-b-lakish» n t) : torahBar «rabbi-shimon-b-lakish» (n+n) t ↔ t≤2*n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold torahBar at *
  grind

end Talmud.HalfSeverity
