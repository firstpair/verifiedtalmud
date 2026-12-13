import VerifiedTalmud.Catalog

namespace Talmud.NarrativeAndNorm
open Catalog

/- SOURCE: Sanhedrin 57a:1–2.
MODELING: Separate the school of Rabbi Yishmael's identification of what corruption denotes from the rival suggestion that the verse merely reports behavior. LegalRule means the prohibition is established by this verse, not that none exists elsewhere. -/

def description (corruption : Prop) (conduct : Prop) := corruption → conduct

def derivation (corruption : Prop) (legalRule : Prop) := corruption → legalRule

def descriptiveOnly (conduct : Prop) (legalRule : Prop) := conduct ∧ ¬legalRule

theorem semanticAgreementInsufficient (corruption : Prop) (conduct : Prop) (legalRule : Prop) : descriptiveOnly conduct legalRule → (description corruption conduct ∧ ¬derivation corruption legalRule ↔ corruption) := by
  unfold description derivation descriptiveOnly at *
  grind

theorem extraBridge (corruption : Prop) (conduct : Prop) (legalRule : Prop) : corruption → description corruption conduct → (derivation corruption legalRule ↔ (conduct → legalRule)) := by
  unfold description derivation at *
  grind

end Talmud.NarrativeAndNorm
