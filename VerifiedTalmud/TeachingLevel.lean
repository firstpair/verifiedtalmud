import VerifiedTalmud.Catalog

namespace Talmud.TeachingLevel
open Catalog

/- SOURCE: Megillah 21a:15.
MODELING: Compare Abbahu's specific prohibition of couch versus ground to a symmetrical equal-level principle in a two-level setting. The latter is a possible strengthening. -/

def specific (p : Person) (teacherRaised : Prop) (discipleRaised : Prop) := p=«rabbi-abahu» ∧ ¬(teacherRaised ∧ ¬discipleRaised)

def symmetric (teacherRaised : Prop) (discipleRaised : Prop) := teacherRaised ↔ discipleRaised

theorem extraProhibition (teacherRaised : Prop) (discipleRaised : Prop) : specific «rabbi-abahu» teacherRaised discipleRaised ∧ ¬symmetric teacherRaised discipleRaised ↔ ¬teacherRaised ∧ discipleRaised := by
  unfold specific symmetric at *
  grind

theorem mutualComparison (teacherRaised : Prop) (discipleRaised : Prop) : specific «rabbi-abahu» teacherRaised discipleRaised ∧ specific «rabbi-abahu» discipleRaised teacherRaised ↔ symmetric teacherRaised discipleRaised := by
  unfold specific symmetric at *
  grind

end Talmud.TeachingLevel
