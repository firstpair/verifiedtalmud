import VerifiedTalmud.Catalog

namespace Talmud.DifferentFoodCriteria
open Catalog

/- SOURCE: Chullin 33a:4–6.
MODELING: Test Rav Aha bar Yaakov's proposed distinction that the first group's criterion depends on a valid rite and the second's on death. Restrict to the stated temporal issue. The proposal is challenged, not a ruling here. -/

def proposal (p : Person) (rite : Prop) (death : Prop) (firstAllowed : Prop) (secondAllowed : Prop) := p=«rav-aha-b-yaakov» ∧ (firstAllowed ↔ rite) ∧ (secondAllowed ↔ death)

def objection (p : Person) (firstAllowed : Prop) (secondAllowed : Prop) := p=«rav-pappa» ∧ (firstAllowed → secondAllowed)

theorem reasonForHesitation (rite : Prop) (death : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : proposal «rav-aha-b-yaakov» rite death firstAllowed secondAllowed → (objection «rav-pappa» firstAllowed secondAllowed ↔ (rite → death)) := by
  unfold proposal objection at *
  grind

theorem counterexampleDomain (rite : Prop) (death : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : proposal «rav-aha-b-yaakov» rite death firstAllowed secondAllowed → (¬objection «rav-pappa» firstAllowed secondAllowed ↔ rite ∧ ¬death) := by
  unfold proposal objection at *
  grind

end Talmud.DifferentFoodCriteria
