import VerifiedTalmud.Catalog

namespace Talmud.PledgeRationale
open Catalog

/- SOURCE: Sanhedrin 21a:6.
MODELING: Reconstruct the rationale behind Shimon's objection in the case requiring collateral to be returned. Treat the chain as conditional on the reported risk to reputation. -/

def chain (p : Person) (takes : Prop) (returns : Prop) (reputation : Prop) (harm : Prop) := p=«shimon-bar-yochai» ∧ (takes → returns) ∧ (returns → reputation) ∧ (reputation → harm)

theorem indirectConsequence (takes : Prop) (returns : Prop) (reputation : Prop) (harm : Prop) : chain «shimon-bar-yochai» takes returns reputation harm → takes → harm := by
  unfold chain at *
  grind

theorem whereTheArgumentBreaks (takes : Prop) (returns : Prop) (reputation : Prop) (harm : Prop) : chain «shimon-bar-yochai» takes returns reputation harm → ¬harm → ¬takes ∧ chain «shimon-bar-yochai» False False True True := by
  unfold chain at *
  grind

end Talmud.PledgeRationale
