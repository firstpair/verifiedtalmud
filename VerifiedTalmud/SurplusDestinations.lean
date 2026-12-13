import VerifiedTalmud.Catalog

namespace Talmud.SurplusDestinations
open Catalog
set_option autoImplicit false

def gift (p : Person) (s h g : Nat) := p=«rav-chisda» ∧ g=s ∨ p=«rabbah-b-nachmani» ∧ g=s+h

theorem gap (s h a b : Nat) (x : gift «rav-chisda» s h a) (y : gift «rabbah-b-nachmani» s h b) : a≤b ∧ b-a=h := by
  have distinct : «rav-chisda» ≠ «rabbah-b-nachmani» := by decide
  unfold gift at *
  grind

theorem identify (s h g : Nat) (x : gift «rav-chisda» s h g ∨ gift «rabbah-b-nachmani» s h g) (y : 0<h) : (gift «rabbah-b-nachmani» s h g ↔ s<g) ∧ (gift «rav-chisda» s h g ↔ ¬s<g) := by
  have distinct : «rav-chisda» ≠ «rabbah-b-nachmani» := by decide
  unfold gift at *
  grind

end Talmud.SurplusDestinations
