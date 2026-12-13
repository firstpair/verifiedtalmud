import VerifiedTalmud.Catalog

namespace Talmud.TwoIndependentRulings
open Catalog

/- SOURCE: Bava Metzia 38b:7–9.
MODELING: Model Samuel’s paired approvals and the proposed objection that preservation of capital explains one without the other. Shared denotes one sufficient rationale. -/

def pair (p : Person) (sale : Prop) (management : Prop) := p=«shmuel-(amora)» ∧ sale ∧ management

def separatePaths (sale : Prop) (management : Prop) (loss : Prop) (shared : Prop) := (loss → sale) ∧ (shared → sale ∧ management)

theorem noCommonNecessity (sale : Prop) (management : Prop) : pair «shmuel-(amora)» sale management → separatePaths sale management True False := by
  unfold pair separatePaths at *
  grind

theorem transferGap (sale : Prop) (loss : Prop) (shared : Prop) : sale → loss → (separatePaths sale False loss shared ↔ ¬shared) := by
  unfold separatePaths at *
  grind

end Talmud.TwoIndependentRulings
