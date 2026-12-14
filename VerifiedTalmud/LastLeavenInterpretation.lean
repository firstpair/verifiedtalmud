import VerifiedTalmud.Catalog

namespace Talmud.LastLeavenInterpretation
open Catalog

/- SOURCE: Pesachim 27a:1–2.
MODELING: Hold both additions below the independent threshold. Compare Abaye's requirement of prior removal when the permitted leaven is last with the proposed sequence-only reading. Exclude simultaneity. -/

def abayeTest (p : Person) (removed : Prop) (lastAllowed : Prop) := p=abaye ∧ lastAllowed ∧ removed

def sequenceRule (p : Person) (lastAllowed : Prop) := p=Person.eliezer ∧ lastAllowed

theorem differentDecisions (removed : Prop) (lastAllowed : Prop) : ¬(abayeTest abaye removed lastAllowed ↔ sequenceRule Person.eliezer lastAllowed) ↔ lastAllowed ∧ ¬removed := by
  unfold abayeTest sequenceRule at *
  grind

theorem effectOfRemoval (lastAllowed : Prop) : ¬(abayeTest abaye True lastAllowed ↔ abayeTest abaye False lastAllowed) ↔ sequenceRule Person.eliezer lastAllowed := by
  unfold abayeTest sequenceRule at *
  grind

end Talmud.LastLeavenInterpretation
