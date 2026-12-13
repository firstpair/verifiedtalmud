import VerifiedTalmud.Catalog

namespace Talmud.SingularWitnessVoice
open Catalog

/- SOURCE: Makkot 23b:12–13.
MODELING: Reconstruct Elazar's homily in Samuel's court. Assume only the collective answer or the heavenly voice and that the collective answer would be grammatically plural. This is a textual argument. -/

def reported (p : Person) (singular : Prop) := p=«rabbi-elazar-b-pedat» ∧ singular

def agreement (crowd : Prop) (singular : Prop) := crowd → ¬singular

def alternatives (crowd : Prop) (heaven : Prop) := crowd ∨ heaven

theorem singularSelectsASource (crowd : Prop) (heaven : Prop) (singular : Prop) : reported «rabbi-elazar-b-pedat» singular → agreement crowd singular → alternatives crowd heaven → heaven ∧ ¬crowd := by
  unfold reported agreement alternatives at *
  grind

theorem withoutExhaustiveSources (singular : Prop) : reported «rabbi-elazar-b-pedat» singular → agreement False singular ∧ ¬alternatives False False := by
  unfold reported agreement alternatives at *
  grind

end Talmud.SingularWitnessVoice
