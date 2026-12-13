import VerifiedTalmud.Catalog

namespace Talmud.OpeningAndClosingStages
open Catalog

/- SOURCE: Avodah Zarah 28b:12.
MODELING: Read Rav Yehuda's list as textual categories. Other is a separate listed ground. Compare stage-specific wording with a hypothetical stage-neutral version. No medical conclusions. -/

def listed (p : Person) (initial : Prop) (other : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (initial ∨ other)

def broad (initial : Prop) (late : Prop) (other : Prop) := initial ∨ late ∨ other

theorem consequenceOfTheExclusion (initial : Prop) (late : Prop) (other : Prop) : broad initial late other ∧ ¬listed «rav-yehudah-b-yechezkel» initial other ↔ late ∧ ¬initial ∧ ¬other := by
  unfold listed broad at *
  grind

theorem replacingAStage (other : Prop) : listed «rav-yehudah-b-yechezkel» True other ∧ listed «rav-yehudah-b-yechezkel» False other ↔ other := by
  unfold listed at *
  grind

end Talmud.OpeningAndClosingStages
