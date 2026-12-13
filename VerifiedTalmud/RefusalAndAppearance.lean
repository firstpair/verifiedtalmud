import VerifiedTalmud.Catalog

namespace Talmud.RefusalAndAppearance
open Catalog

/- SOURCE: Yevamot 12a:10–13.
MODELING: Compare refusal before and after the levirate bond arises. Late denotes refusal directed to the yavam. Track the father case in Rami bar Yehezkel’s teaching and the Gemara's appearance rationale. -/

def teaching (p : Person) (late : Prop) (allowed : Prop) := p=«rami-b-yechezkel» ∧ (allowed ↔ ¬late)

def explanation (late : Prop) (appearance : Prop) := appearance ↔ late

theorem consequentRestriction (late : Prop) (appearance : Prop) (allowed : Prop) : teaching «rami-b-yechezkel» late allowed → explanation late appearance → (appearance ↔ ¬allowed) := by
  unfold teaching explanation at *
  grind

theorem uprootingAlone (late : Prop) : ¬teaching «rami-b-yechezkel» late True ↔ late := by
  unfold teaching at *
  grind

end Talmud.RefusalAndAppearance
