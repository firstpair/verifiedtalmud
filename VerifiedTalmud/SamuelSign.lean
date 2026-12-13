import VerifiedTalmud.Catalog

namespace Talmud.SamuelSign
open Catalog

/- SOURCE: Chullin 95b:11–12.
MODELING: Distinguish the verse about biblical Samuel from Yohanan’s inference about the Babylonian sage Shmuel. The narrative corrects the inference while explaining the journey. -/

def report (p : Person) (verse : Prop) (died : Prop) (cancelled : Prop) := p=«shmuel-(amora)» ∧ verse ∧ ¬died ∧ cancelled

theorem competingImplications (verse : Prop) (died : Prop) (cancelled : Prop) : report «shmuel-(amora)» verse died cancelled → (verse → cancelled) ∧ ¬(verse → died) := by
  unfold report at *
  grind

theorem noReverseInference (verse : Prop) (died : Prop) (cancelled : Prop) : report «shmuel-(amora)» verse died cancelled → (died → cancelled) ∧ ¬(cancelled → died) := by
  unfold report at *
  grind

end Talmud.SamuelSign
