import VerifiedTalmud.Catalog

namespace Talmud.OpposedSafeguards
open Catalog
set_option autoImplicit false

def strict (p : Person) (g w : Prop) := p=«rabbi-meir» ∧ ¬g ∧ w ∨ p=«rabbi-yose-b-chalafta» ∧ g ∧ ¬w

theorem order (g w x y : Prop) (a : strict «rabbi-meir» g w) (b : strict «rabbi-yose-b-chalafta» x y) : (g → x) ∧ ¬(w → y) ∧ ¬(x → g) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold strict at *
  grind

theorem mixed (g w : Prop) : (¬strict «rabbi-meir» g w ∧ ¬strict «rabbi-yose-b-chalafta» g w) ↔ (g ↔ w) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold strict at *
  grind

end Talmud.OpposedSafeguards
