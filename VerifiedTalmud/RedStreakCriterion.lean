import VerifiedTalmud.Catalog

namespace Talmud.RedStreakCriterion
open Catalog
set_option autoImplicit false

def withoutPeeling (p : Person) (y r s a : Prop) := p=«mar-b-rav-ashi» ∧ ((¬y → (r ↔ s)) ∧ (a ↔ y ∨ ¬s))

theorem test (y r s a : Prop) (h : withoutPeeling «mar-b-rav-ashi» y r s a) : (¬a ↔ ¬y ∧ r) := by
  unfold withoutPeeling at *
  grind

theorem infer (y r s a : Prop) (h : withoutPeeling «mar-b-rav-ashi» y r s a) (k : r) (l : a) : y ∧ (¬s → ¬(r ↔ s)) := by
  unfold withoutPeeling at *
  grind

end Talmud.RedStreakCriterion
