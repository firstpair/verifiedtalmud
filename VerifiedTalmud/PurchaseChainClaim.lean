import VerifiedTalmud.Catalog

namespace Talmud.PurchaseChainClaim
open Catalog

/- SOURCE: Bava Batra 36a:2.
MODELING: Model Rava's stated credibility route through personal observation, subsequent purchase and the availability of the alternative direct claim. No decision on other grounds. -/

def chain (p : Person) (sawFirst : Prop) (resale : Prop) (directAlternative : Prop) := p=rava ∧ sawFirst ∧ resale ∧ directAlternative

def story (sawFirst : Prop) (resale : Prop) := sawFirst ∧ resale

theorem additionalPremise (sawFirst : Prop) (resale : Prop) (directAlternative : Prop) : story sawFirst resale ∧ ¬chain rava sawFirst resale directAlternative ↔ sawFirst ∧ resale ∧ ¬directAlternative := by
  unfold chain story at *
  grind

theorem alternativeAlone (sawFirst : Prop) (resale : Prop) (directAlternative : Prop) : directAlternative → (¬chain rava sawFirst resale directAlternative ↔ ¬sawFirst ∨ ¬resale) := by
  unfold chain at *
  grind

end Talmud.PurchaseChainClaim
