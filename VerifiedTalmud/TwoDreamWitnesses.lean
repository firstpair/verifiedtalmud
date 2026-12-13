import VerifiedTalmud.Catalog

namespace Talmud.TwoDreamWitnesses
open Catalog

/- SOURCE: Berakhot 55b:18.
MODELING: Elazar's explanation gives each dreamer access to his own dream and the other person's interpretation. Model verification by pooling the two kinds of information rather than equating a dream with its interpretation. -/

def distribution (p : Person) (baker : Prop) (seesCup : Prop) (cup : Prop) (seesBaker : Prop) := p=«rabbi-elazar-b-pedat» ∧ baker ∧ seesCup ∧ cup ∧ seesBaker

def bothChecks (baker : Prop) (seesCup : Prop) (cup : Prop) (seesBaker : Prop) := (baker ∧ seesBaker) ∧ (cup ∧ seesCup)

theorem crossVerification (baker : Prop) (seesCup : Prop) (cup : Prop) (seesBaker : Prop) : distribution «rabbi-elazar-b-pedat» baker seesCup cup seesBaker → bothChecks baker seesCup cup seesBaker := by
  unfold distribution bothChecks at *
  grind

theorem losingOneChannel (baker : Prop) (seesCup : Prop) (cup : Prop) (seesBaker : Prop) : distribution «rabbi-elazar-b-pedat» baker seesCup cup seesBaker → ¬bothChecks baker seesCup cup False ∧ (cup ∧ seesCup) := by
  unfold distribution bothChecks at *
  grind

end Talmud.TwoDreamWitnesses
