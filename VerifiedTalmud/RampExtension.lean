import VerifiedTalmud.Catalog

namespace Talmud.RampExtension
open Catalog

/- SOURCE: Menachot 57b:16–18.
MODELING: Compare the reach of the altar prohibition to the ramp in the cited class. Other destinations are outside the model. -/

def rampExtension (p : Person) (altar : Prop) (ramp : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (altar ∨ ramp)) ∨ (p=«rabbi-elazar-b-pedat» ∧ (altar))

theorem contrast (altar : Prop) (ramp : Prop) : rampExtension «rabbi-yochanan-b-napacha» altar ramp ∧ ¬rampExtension «rabbi-elazar-b-pedat» altar ramp ↔ ramp ∧ ¬altar := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold rampExtension; grind

theorem intersection (altar : Prop) (ramp : Prop) : rampExtension «rabbi-yochanan-b-napacha» altar ramp ∧ rampExtension «rabbi-elazar-b-pedat» altar ramp ↔ altar := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold rampExtension; grind

end Talmud.RampExtension
