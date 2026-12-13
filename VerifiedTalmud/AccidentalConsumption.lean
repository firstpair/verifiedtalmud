import VerifiedTalmud.Catalog

namespace Talmud.AccidentalConsumption
open Catalog

/- SOURCE: Kiddushin 54b:2–3.
MODELING: Use Ravin's correction to the report about Meir. Contrast the special eating case with the general intentional-use rule, not the rejected explanation in terms of liability alone. -/

def base (p : Person) (deliberate : Prop) := p=«rabbi-meir» ∧ deliberate

def withException (p : Person) (deliberate : Prop) (consumption : Prop) := p=«ravin» ∧ (deliberate ∨ consumption)

theorem exactException (deliberate : Prop) (consumption : Prop) : withException «ravin» deliberate consumption ∧ ¬base «rabbi-meir» deliberate ↔ consumption ∧ ¬deliberate := by
  unfold base withException at *
  grind

theorem probingIntent (consumption : Prop) : (withException «ravin» True consumption ↔ withException «ravin» False consumption) ↔ consumption := by
  unfold withException at *
  grind

end Talmud.AccidentalConsumption
