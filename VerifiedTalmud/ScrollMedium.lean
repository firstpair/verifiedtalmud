import VerifiedTalmud.Catalog

namespace Talmud.ScrollMedium
open Catalog
set_option autoImplicit false

def hypotheses (p : Person) (l i d : Prop) := p=«rabbah-b-rav-huna» ∧ (l ∧ (i ∨ ¬d))

theorem medium (l i d : Prop) (h : ¬i) : (hypotheses «rabbah-b-rav-huna» l i d ↔ l ∧ ¬d) := by
  unfold hypotheses at *
  grind

theorem retraction (l i d : Prop) (h : hypotheses «rabbah-b-rav-huna» l i d) (x : ¬i) : l ∧ ¬d ∧ ¬hypotheses «rabbah-b-rav-huna» False i d := by
  unfold hypotheses at *
  grind

end Talmud.ScrollMedium
