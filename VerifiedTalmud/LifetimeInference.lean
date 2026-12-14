import VerifiedTalmud.Catalog

namespace Talmud.LifetimeInference
open Catalog
set_option autoImplicit false

def routes (p : Person) (l f k : Prop) := p=«rav-huna» ∧ (l ∧ (k → f))

theorem alternatives (l : Prop) : (routes «rav-huna» l False False ∧ routes «rav-huna» l True False ∧ routes «rav-huna» l True True) ↔ l := by
  unfold routes at *
  grind

theorem added (l f k : Prop) (x : routes «rav-huna» l f k) (h : k) : f ∧ ¬(routes «rav-huna» l False k) ∧ routes «rav-huna» l f False := by
  unfold routes at *
  grind

end Talmud.LifetimeInference
