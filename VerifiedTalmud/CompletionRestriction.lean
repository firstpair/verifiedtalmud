import VerifiedTalmud.Catalog

namespace Talmud.CompletionRestriction
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:5:6.
MODELING: Compare the apparent general ban on finished for unfinished produce with Isaac ben Eleazar’s restriction to floor and press. -/

def general (finished : Prop) (unfinished : Prop) := finished ∧ unfinished

def restricted (p : Person) (finished : Prop) (unfinished : Prop) (floor : Prop) (press : Prop) := p=«rabbi-yitzhak-b-elazar» ∧ finished ∧ unfinished ∧ (floor ∨ press)

theorem excessCoverage (finished : Prop) (unfinished : Prop) (floor : Prop) (press : Prop) : general finished unfinished ∧ ¬restricted «rabbi-yitzhak-b-elazar» finished unfinished floor press ↔ finished ∧ unfinished ∧ ¬floor ∧ ¬press := by
  unfold general restricted at *
  grind

theorem agreementCriterion (finished : Prop) (unfinished : Prop) (floor : Prop) (press : Prop) : floor ∨ press → (general finished unfinished ↔ restricted «rabbi-yitzhak-b-elazar» finished unfinished floor press) := by
  unfold general restricted at *
  grind

end Talmud.CompletionRestriction
