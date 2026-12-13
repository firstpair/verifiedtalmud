import VerifiedTalmud.Catalog

namespace Talmud.TitheIntentReading
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:7:7.
MODELING: Jonah states a missing intention for each case. Leave the other intention open. Compare Abin’s fuller specification. -/

def partialRule (p : Person) (tithe : Prop) (his : Prop) (hers : Prop) := p=«rabbi-yonah» ∧ (tithe → ¬hers) ∧ (¬tithe → ¬his)

def fullRule (p : Person) (tithe : Prop) (his : Prop) (hers : Prop) := p=«rabbi-abun-jerusalem» ∧ ¬hers ∧ (his ↔ tithe)

theorem refinement (tithe : Prop) (his : Prop) (hers : Prop) : fullRule «rabbi-abun-jerusalem» tithe his hers → partialRule «rabbi-yonah» tithe his hers := by
  unfold partialRule fullRule at *
  grind

theorem openCases (tithe : Prop) (his : Prop) (hers : Prop) : partialRule «rabbi-yonah» tithe his hers ∧ ¬fullRule «rabbi-abun-jerusalem» tithe his hers ↔ ¬his ∧ ((tithe ∧ ¬hers) ∨ (¬tithe ∧ hers)) := by
  unfold partialRule fullRule at *
  grind

end Talmud.TitheIntentReading
