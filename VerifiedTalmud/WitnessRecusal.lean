import VerifiedTalmud.Catalog

namespace Talmud.WitnessRecusal
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 3:1:9.
MODELING: Model Huna's potential testimony in this case. Starting as a judge, he remains one unless he withdraws. The bar on combining roles follows the case, so merely changing court is not a substitute for recusal. The separate-court arrangement here is an example and not claimed necessary by the rule. -/

def roleRule (called : Prop) (recuses : Prop) := ¬(called ∧ ¬recuses)

def arrangement (p : Person) (called : Prop) (recuses : Prop) (otherCourt : Prop) := p=«rav-huna» ∧ called ∧ recuses ∧ otherCourt

theorem separatingRoles (called : Prop) (recuses : Prop) (otherCourt : Prop) : called → otherCourt → (roleRule called recuses ↔ arrangement «rav-huna» called recuses otherCourt) := by
  unfold roleRule arrangement at *
  grind

theorem scopeOfTheIncident (called : Prop) (recuses : Prop) (otherCourt : Prop) : called → (roleRule called recuses ∧ ¬arrangement «rav-huna» called recuses otherCourt ↔ recuses ∧ ¬otherCourt) := by
  unfold roleRule arrangement at *
  grind

end Talmud.WitnessRecusal
