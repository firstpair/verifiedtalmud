import VerifiedTalmud.Catalog

namespace Talmud.TwoCorridorExplanations
open Catalog
set_option autoImplicit false

def comparison (p : Person) (i h : Prop) := p=«rav-huna» ∧ ((h ↔ i))

theorem coincide (i f h : Prop) (x : comparison «rav-huna» i h) : ((h ↔ i ∧ f) ↔ (i → f)) := by
  unfold comparison at *
  grind

theorem split (a b : Prop) (x : comparison «rav-huna» True a) (y : comparison «rav-huna» False b) : (a ∧ ¬b) ∧ ¬(comparison «rav-huna» True a ∧ comparison «rav-huna» True b) := by
  unfold comparison at *
  grind

end Talmud.TwoCorridorExplanations
