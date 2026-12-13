import VerifiedTalmud.Catalog

namespace Talmud.WitnessRebuttal
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:4:5.
MODELING: Yose ben Abun describes three sets of witnesses. Model a challenge as defeating the immediately preceding evidence only. Survival does not establish truth. -/

def live (p : Person) (primary : Prop) (rebuttal : Prop) (defeat : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ primary ∧ ¬(rebuttal ∧ ¬defeat)

def unanswered (primary : Prop) (rebuttal : Prop) := primary ∧ ¬rebuttal

theorem restoration (primary : Prop) (rebuttal : Prop) (defeat : Prop) : live «rebbi-yose-b-rebbu-abun» primary rebuttal defeat ∧ ¬unanswered primary rebuttal ↔ primary ∧ rebuttal ∧ defeat := by
  unfold live unanswered at *
  grind

theorem sensitivity (primary : Prop) (rebuttal : Prop) : live «rebbi-yose-b-rebbu-abun» primary rebuttal True ∧ ¬live «rebbi-yose-b-rebbu-abun» primary rebuttal False ↔ primary ∧ rebuttal := by
  unfold live at *
  grind

end Talmud.WitnessRebuttal
