import VerifiedTalmud.Catalog

namespace Talmud.PotentialityAxes
open Catalog
set_option autoImplicit false

def reading (p : Person) (m s u : Prop) := (p=«rabbah-b-nachmani» ∧ (u ↔ ¬m)) ∨ (p=«rav-chisda» ∧ (u ↔ s))

theorem divergence (m s u v : Prop) (x : reading «rabbah-b-nachmani» m s u) (y : reading «rav-chisda» m s v) : (¬(u ↔ v) ↔ (m ↔ s)) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold reading at *
  grind

theorem identify (m s u v : Prop) (x : reading «rabbah-b-nachmani» m s u) (y : reading «rav-chisda» m s v) (h : v ∧ ¬u) : m ∧ s ∧ ¬(reading «rav-chisda» m s u) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold reading at *
  grind

end Talmud.PotentialityAxes
