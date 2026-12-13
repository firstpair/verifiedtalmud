import VerifiedTalmud.Catalog

namespace Talmud.ConfusionConcern
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:2:6.
MODELING: Represent Ila’s explanation as withholding combination of otherwise similar items if a single species across years could be mistaken for permission to tithe one from the other. -/

def broad (similar : Prop) := similar

def restricted (p : Person) (similar : Prop) (same : Prop) (crossYear : Prop) := p=«rabbi-ila-jerusalem» ∧ similar ∧ ¬(same ∧ crossYear)

theorem failureOfAnalogy (similar : Prop) (same : Prop) (crossYear : Prop) : broad similar ∧ ¬restricted «rabbi-ila-jerusalem» similar same crossYear ↔ similar ∧ same ∧ crossYear := by
  unfold broad restricted at *
  grind

theorem residualPermission (similar : Prop) (same : Prop) (crossYear : Prop) : similar → crossYear → (restricted «rabbi-ila-jerusalem» similar same crossYear ↔ ¬same) := by
  unfold restricted at *
  grind

end Talmud.ConfusionConcern
