import VerifiedTalmud.Catalog

namespace Talmud.ReversingJudgment
open Catalog

/- SOURCE: Sanhedrin 31a:17–19.
MODELING: For the first question, distinguish prospective instruction from Rabba bar Rav Huna's stronger consequence of remanding a completed contrary judgment. Model only this ground of remand. -/

def completed (otherRuling : Prop) (issued : Prop) := issued ∧ otherRuling

def correction (p : Person) (otherRuling : Prop) (issued : Prop) (returned : Prop) := p=«rabbah-b-rav-huna» ∧ (returned ↔ issued ∧ otherRuling)

theorem differenceAfterJudgment (otherRuling : Prop) (issued : Prop) (returned : Prop) : correction «rabbah-b-rav-huna» otherRuling issued returned → (returned ↔ completed otherRuling issued) := by
  unfold completed correction at *
  grind

theorem observingFinality (otherRuling : Prop) (issued : Prop) (returned : Prop) : correction «rabbah-b-rav-huna» otherRuling issued returned → ¬returned → (issued → ¬otherRuling) ∧ correction «rabbah-b-rav-huna» True False False ∧ correction «rabbah-b-rav-huna» False False False := by
  unfold correction at *
  grind

end Talmud.ReversingJudgment
