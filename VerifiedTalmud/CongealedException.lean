import VerifiedTalmud.Catalog

namespace Talmud.CongealedException
open Catalog
set_option autoImplicit false

def account (p : Person) (d r e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d ∧ ¬e → ¬r))

theorem force (d r : Prop) (h : account «rabbi-yochanan-b-napacha» d r False) (x : r) : ¬d := by
  unfold account at *
  grind

theorem domain (d r e : Prop) (x : account «rabbi-yochanan-b-napacha» d r e) (y : d) (z : r) : e ∧ ¬ account «rabbi-yochanan-b-napacha» d r False := by
  unfold account at *
  grind

end Talmud.CongealedException
