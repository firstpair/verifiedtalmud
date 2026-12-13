import VerifiedTalmud.Catalog

namespace Talmud.UnexpectedMeeting
open Catalog

/- SOURCE: Gittin 65b:3.
MODELING: Elazar’s concern about an encounter despite a western route. Model the hypothetical receipt in transit without asserting it happened. -/

def caseRule (p : Person) (west : Prop) (met : Prop) (received : Prop) := p=«rabbi-elazar-b-pedat» ∧ west ∧ met ∧ received

def delay (west : Prop) (received : Prop) := west → ¬received

theorem noGuaranteedDelay (west : Prop) (met : Prop) (received : Prop) : caseRule «rabbi-elazar-b-pedat» west met received → ¬delay west received := by
  unfold caseRule delay at *
  grind

theorem relevantEncounter (west : Prop) (met : Prop) (received : Prop) : (received → met) → (¬delay west received ↔ caseRule «rabbi-elazar-b-pedat» west met received) := by
  unfold caseRule delay at *
  grind

end Talmud.UnexpectedMeeting
