import VerifiedTalmud.Catalog

namespace Talmud.VisibilityObjection
open Catalog
set_option autoImplicit false

def objection (p : Person) (s l c : Prop) := p=«abaye» ∧ ((c → l) ∧ (l → s))

theorem reply (s l c : Prop) (h : objection «abaye» s l c) (k : ¬s) : ¬l ∧ ¬c := by
  unfold objection at *
  grind

theorem test (s l c : Prop) (h : objection «abaye» s l c) (k : c) : s ∧ l := by
  unfold objection at *
  grind

end Talmud.VisibilityObjection
