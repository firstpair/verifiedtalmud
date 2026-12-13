import VerifiedTalmud.Catalog

namespace Talmud.EatingAndUseException
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 3:1:3–4.
MODELING: Model the reported inference to forbidden benefit in the express exception and water analogy cases only. Neither cancels the underlying eating prohibition. -/

def inferred (p : Person) (banned : Prop) (express : Prop) (waterAnalogy : Prop) := p=«rabbi-elazar-b-pedat» ∧ banned ∧ ¬(express ∨ waterAnalogy)

def literalOnly (banned : Prop) (express : Prop) := banned ∧ ¬express

theorem analogyMatters (banned : Prop) (express : Prop) (waterAnalogy : Prop) : literalOnly banned express ∧ ¬inferred «rabbi-elazar-b-pedat» banned express waterAnalogy ↔ banned ∧ ¬express ∧ waterAnalogy := by
  unfold inferred literalOnly at *
  grind

theorem noInverseInference (express : Prop) (waterAnalogy : Prop) : waterAnalogy → ¬inferred «rabbi-elazar-b-pedat» True express waterAnalogy ∧ ¬inferred «rabbi-elazar-b-pedat» False express waterAnalogy := by
  unfold inferred at *
  grind

end Talmud.EatingAndUseException
