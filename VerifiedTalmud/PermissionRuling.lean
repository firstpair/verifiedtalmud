import VerifiedTalmud.Catalog

namespace Talmud.PermissionRuling
open Catalog
set_option autoImplicit false

def adoption (p : Person) (t f : Prop) := (p=«rabbi-simlai» ∨ p=«rebbi-simai» ∨ p=«shmuel-(amora)») ∧ (f ↔ t)

theorem uniform (t a b : Prop) (x : adoption «rabbi-simlai» t a) (y : adoption «rebbi-simai» t b) : (a ↔ b) ∧ ((a ∨ b) ↔ t) := by
  unfold adoption at *
  grind

theorem limited (t a b : Prop) (x : adoption «rabbi-simlai» t a) (y : adoption «shmuel-(amora)» t b) (h : a ∨ b) : b ∧ t ∧ a := by
  unfold adoption at *
  grind

end Talmud.PermissionRuling
