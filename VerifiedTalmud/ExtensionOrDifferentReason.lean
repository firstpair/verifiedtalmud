import VerifiedTalmud.Catalog

namespace Talmud.ExtensionOrDifferentReason
open Catalog

/- SOURCE: Ketubot 84a:4–5.
MODELING: Evaluate the proposed distinction between Rav and Gamliel's son Shimon before the objection. The condition is assumed to oppose the stated rule. -/

def narrow (p : Person) (torah : Prop) (voided : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (voided ↔ torah)

def extended (p : Person) (voided : Prop) := p=rav ∧ voided

theorem whatTheExtensionAdds (torah : Prop) (voided : Prop) : extended rav voided ∧ ¬narrow «rabban-shimon-b-gamliel-(ii)» torah voided ↔ voided ∧ ¬torah := by
  unfold narrow extended at *
  grind

theorem noConflictingTorahOutcome (torah : Prop) (voided : Prop) : torah → (narrow «rabban-shimon-b-gamliel-(ii)» torah voided ↔ extended rav voided) := by
  unfold narrow extended at *
  grind

end Talmud.ExtensionOrDifferentReason
