import VerifiedTalmud.Catalog

namespace Talmud.KindsAtSea
open Catalog
set_option autoImplicit false

def scope (p : Person) (k l b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (k → l ∨ b)

theorem alternative (k l b : Prop) (x : scope «rabbi-shimon-b-lakish» k l b) (h : k) (a : ¬b) : l ∧ ¬(l → b) := by
  unfold scope at *
  grind

theorem limit (l : Prop) : (scope «rabbi-shimon-b-lakish» True l False ∧ scope «rabbi-shimon-b-lakish» True l True) ↔ l := by
  unfold scope at *
  grind

end Talmud.KindsAtSea
