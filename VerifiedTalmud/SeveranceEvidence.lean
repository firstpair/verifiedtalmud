import VerifiedTalmud.Catalog

namespace Talmud.SeveranceEvidence
open Catalog

/- SOURCE: Sanhedrin 105a:3.
MODELING: Shmuel’s dialogue challenges the two proposed analogies. Treat the named traces as necessary for the proposed severance argument alone. -/

def test (p : Person) (deed : Prop) (creditor : Prop) (finalBreak : Prop) := p=«shmuel-(amora)» ∧ (finalBreak → deed ∨ creditor)

theorem dualRebuttal (deed : Prop) (creditor : Prop) (finalBreak : Prop) : test «shmuel-(amora)» deed creditor finalBreak → ¬deed → ¬creditor → ¬finalBreak := by
  unfold test at *
  grind

theorem alternativeRoute (deed : Prop) (creditor : Prop) (finalBreak : Prop) : test «shmuel-(amora)» deed creditor finalBreak → ¬deed → finalBreak → creditor := by
  unfold test at *
  grind

end Talmud.SeveranceEvidence
