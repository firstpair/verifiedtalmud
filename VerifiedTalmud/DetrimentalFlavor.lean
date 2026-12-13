import VerifiedTalmud.Catalog

namespace Talmud.DetrimentalFlavor
open Catalog

/- SOURCE: Avodah Zarah 67b:4–5.
MODELING: Restrict the account to the two directions of flavor change. Do not extend the rulings to neutral flavor. -/

def allChanges (p : Person) (improves : Prop) (worsens : Prop) (barred : Prop) := p=«rabbi-meir» ∧ (improves ∨ worsens → barred)

def goodOnly (p : Person) (improves : Prop) (worsens : Prop) (barred : Prop) := p=«shimon-bar-yochai» ∧ (improves → barred) ∧ (worsens → ¬barred)

theorem discriminatingMixture (improves : Prop) (worsens : Prop) (barred : Prop) : allChanges «rabbi-meir» improves worsens barred → (¬goodOnly «shimon-bar-yochai» improves worsens barred ↔ worsens) := by
  unfold allChanges goodOnly at *
  grind

theorem exemptionIdentifiesTheBranch (improves : Prop) (worsens : Prop) (barred : Prop) : improves ∨ worsens → ¬barred → allChanges «rabbi-meir» improves worsens barred ∨ goodOnly «shimon-bar-yochai» improves worsens barred → worsens ∧ ¬improves ∧ goodOnly «shimon-bar-yochai» improves worsens barred ∧ ¬allChanges «rabbi-meir» improves worsens barred := by
  unfold allChanges goodOnly at *
  grind

end Talmud.DetrimentalFlavor
