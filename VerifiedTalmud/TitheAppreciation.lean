import VerifiedTalmud.Catalog

namespace Talmud.TitheAppreciation
open Catalog
set_option autoImplicit false

def gain (v : Prop) (g t r : Nat) := (t+r=g ∧ (¬v → t=g))

theorem hidden (g t r : Nat) (h : gain False g t r) : r=0 ∧ t=g := by
  unfold gain at *
  grind

theorem visible (v : Prop) (g t r : Nat) (x : gain v g t r) (h : t<g) : v ∧ r=g-t ∧ 0<r := by
  unfold gain at *
  grind

end Talmud.TitheAppreciation
