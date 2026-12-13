import VerifiedTalmud.Catalog

namespace Talmud.OilDistributionSources
open Catalog

/- SOURCE: Zevachim 91b:2.
MODELING: Read Shimon's two candidate sources as exhaustive for distributed oil under his assumption. Zeira tests what changes if voluntary oil is admitted as a further candidate. -/

def closed (p : Person) (wafers : Prop) (leper : Prop) (distributed : Prop) := p=«shimon-bar-yochai» ∧ (distributed → wafers ∨ leper)

def expanded (p : Person) (wafers : Prop) (leper : Prop) (voluntary : Prop) (distributed : Prop) := p=«rav-zera» ∧ (distributed → wafers ∨ leper ∨ voluntary)

theorem onlyNewSource (wafers : Prop) (leper : Prop) (voluntary : Prop) (distributed : Prop) : expanded «rav-zera» wafers leper voluntary distributed ∧ ¬closed «shimon-bar-yochai» wafers leper distributed ↔ distributed ∧ voluntary ∧ ¬wafers ∧ ¬leper := by
  unfold closed expanded at *
  grind

theorem distinguishingEvidence (wafers : Prop) (leper : Prop) (voluntary : Prop) (distributed : Prop) : expanded «rav-zera» wafers leper voluntary distributed → distributed → ¬voluntary → ¬wafers → leper ∧ closed «shimon-bar-yochai» wafers leper distributed := by
  unfold closed expanded at *
  grind

end Talmud.OilDistributionSources
