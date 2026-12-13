import VerifiedTalmud.Catalog

namespace Talmud.GreetingAndAssistance
open Catalog

/- SOURCE: Shabbat 89a:5.
MODELING: Track Moses's distinction between initiating a greeting to the master and offering support. Treat fulfillment of the latter request as answering without necessarily greeting. -/

def hesitation (p : Person) (servant : Prop) (greet : Prop) := p=«moses» ∧ (servant → ¬greet)

def response (aid : Prop) (answered : Prop) := aid → answered

theorem noGreetingNeeded (servant : Prop) (greet : Prop) (aid : Prop) (answered : Prop) : hesitation «moses» servant greet → response aid answered → servant → aid → answered ∧ ¬(answered → greet) := by
  unfold hesitation response at *
  grind

theorem conflationPreventsCompliance (servant : Prop) (greet : Prop) (aid : Prop) (answered : Prop) : hesitation «moses» servant greet → response aid answered → servant → (answered → greet) → ¬aid := by
  unfold hesitation response at *
  grind

end Talmud.GreetingAndAssistance
