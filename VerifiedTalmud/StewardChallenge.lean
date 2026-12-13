import VerifiedTalmud.Catalog

namespace Talmud.StewardChallenge
open Catalog
set_option autoImplicit false

def review (p : Person) (d v : Prop) := p=«rav-nachman-b-yaakov» ∧ (v ↔ d) ∨ p=«shmuel-(amora)» ∧ ¬d ∧ v

theorem discrepancy (v : Prop) (a : review «shmuel-(amora)» False v) : ¬ review «rav-nachman-b-yaakov» False v ∧ review «rav-nachman-b-yaakov» True v := by
  have distinct : «rav-nachman-b-yaakov» ≠ «shmuel-(amora)» := by decide
  unfold review at *
  grind

theorem distinguish (d v : Prop) (a : review «rav-nachman-b-yaakov» d v) (b : review «rav-nachman-b-yaakov» (¬d) v) : False := by
  have distinct : «rav-nachman-b-yaakov» ≠ «shmuel-(amora)» := by decide
  unfold review at *
  grind

end Talmud.StewardChallenge
