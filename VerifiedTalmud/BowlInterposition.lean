import VerifiedTalmud.Catalog

namespace Talmud.BowlInterposition
open Catalog

/- SOURCE: Pesachim 46a:3–4.
MODELING: Use Rava's proposed interposition reading before the challenge. Outside Passover the owner either objects or wants retention. Restrict to dough treated as significant at Passover. -/

def reading (p : Person) (passover : Prop) (objects : Prop) (blocks : Prop) := p=rava ∧ (blocks ↔ passover ∨ objects)

theorem seasonalChange (objects : Prop) (blocks : Prop) : reading rava False objects blocks → (¬reading rava True objects blocks ↔ ¬objects) := by
  unfold reading at *
  grind

theorem inferringBothConditions (passover : Prop) (objects : Prop) (blocks : Prop) : reading rava passover objects blocks → ¬blocks → ¬passover ∧ ¬objects ∧ reading rava True False True ∧ reading rava False True True := by
  unfold reading at *
  grind

end Talmud.BowlInterposition
