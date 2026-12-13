import VerifiedTalmud.Catalog

namespace Talmud.BezalelConsultation
open Catalog

/- SOURCE: Berakhot 55a:11.
MODELING: Use the two inferences of suitability in Bezalel’s case. Keep consultation a distinct prerequisite, without turning it into automatic appointment. -/

def responses (p : Person) (divine : Prop) (mosesYes : Prop) (peopleYes : Prop) (asked : Prop) := p=«betzalel» ∧ (divine → mosesYes) ∧ (asked ∧ divine ∧ mosesYes → peopleYes)

def procedure (asked : Prop) (installed : Prop) := installed → asked

theorem collectiveAnswer (divine : Prop) (mosesYes : Prop) (peopleYes : Prop) (asked : Prop) (installed : Prop) : responses «betzalel» divine mosesYes peopleYes asked → procedure asked installed → installed → divine → mosesYes ∧ peopleYes := by
  unfold responses procedure at *
  grind

theorem missingConsultation (divine : Prop) (mosesYes : Prop) (peopleYes : Prop) (asked : Prop) (installed : Prop) : responses «betzalel» divine mosesYes peopleYes asked → procedure asked installed → divine → ¬peopleYes → ¬asked ∧ ¬installed := by
  unfold responses procedure at *
  grind

end Talmud.BezalelConsultation
