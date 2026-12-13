import VerifiedTalmud.Catalog

namespace Talmud.KitePossession
open Catalog
set_option autoImplicit false

def grounds (p : Person) (l v f : Prop) := p=«abaye» ∧ ((f ↔ l ∧ v))

theorem independent (l v f : Prop) (x : grounds «abaye» l v f) (h : l) : (f ↔ v) ∧ ¬grounds «abaye» l (¬v) f := by
  unfold grounds at *
  grind

theorem denial (l v : Prop) : (grounds «abaye» l v False ∧ (l ∨ v)) ↔ (l ↔ ¬v) := by
  unfold grounds at *
  grind

end Talmud.KitePossession
