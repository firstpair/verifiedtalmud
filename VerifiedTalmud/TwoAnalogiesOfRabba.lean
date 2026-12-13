import VerifiedTalmud.Catalog

namespace Talmud.TwoAnalogiesOfRabba
open Catalog

/- SOURCE: Bava Kamma 27a:10–11.
MODELING: Use the two assigned analogies in Rabba's solution. Variables denote outcomes under the two candidate standards, leaving their concrete consequences unspecified. -/

def assignment (p : Person) (humanCase : Prop) (animalCase : Prop) (bodyTest : Prop) (propertyTest : Prop) := p=«rabbah-b-nachmani» ∧ (humanCase ↔ bodyTest) ∧ (animalCase ↔ propertyTest)

def uniform (humanCase : Prop) (animalCase : Prop) (propertyTest : Prop) := (humanCase ↔ propertyTest) ∧ (animalCase ↔ propertyTest)

theorem detectingTheDistinction (humanCase : Prop) (animalCase : Prop) (bodyTest : Prop) (propertyTest : Prop) : assignment «rabbah-b-nachmani» humanCase animalCase bodyTest propertyTest → (uniform humanCase animalCase propertyTest ↔ (bodyTest ↔ propertyTest)) := by
  unfold assignment uniform at *
  grind

theorem oneDifferingOutcome (humanCase : Prop) (animalCase : Prop) (bodyTest : Prop) (propertyTest : Prop) : assignment «rabbah-b-nachmani» humanCase animalCase bodyTest propertyTest → (humanCase ∧ ¬animalCase ↔ bodyTest ∧ ¬propertyTest) := by
  unfold assignment at *
  grind

end Talmud.TwoAnalogiesOfRabba
