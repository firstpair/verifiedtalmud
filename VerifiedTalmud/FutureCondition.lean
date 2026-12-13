import VerifiedTalmud.Catalog

namespace Talmud.FutureCondition
open Catalog
set_option autoImplicit false

def admissible (p : Person) (e f u : Prop) := p=«rabbi-levi-b-hayyata» ∧ (e ∨ f ∧ u)

theorem dependence (e f : Prop) : (admissible «rabbi-levi-b-hayyata» e f True ∧ ¬ admissible «rabbi-levi-b-hayyata» e f False) ↔ f ∧ ¬e := by
  unfold admissible at *
  grind

theorem unspecified (e f u : Prop) (h : e ∨ f) (g : ¬ admissible «rabbi-levi-b-hayyata» e f u) : ¬e ∧ f ∧ ¬u := by
  unfold admissible at *
  grind

end Talmud.FutureCondition
