import VerifiedTalmud.Catalog

namespace Talmud.NeighborRetraction
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:3:5.
MODELING: Compare the ordinary consent bar with Shimon ben Gamliel’s argument about increased traffic. Model this stated ground, without assuming it is the sole possible basis. -/

def standard (agreed : Prop) := ¬agreed

def extended (p : Person) (agreed : Prop) (traffic : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (¬agreed ∨ traffic)

theorem consentDefeated (agreed : Prop) (traffic : Prop) : extended «rabban-shimon-b-gamliel-(ii)» agreed traffic ∧ ¬standard agreed ↔ traffic ∧ agreed := by
  unfold standard extended at *
  grind

theorem whenConsentMatters (traffic : Prop) : (extended «rabban-shimon-b-gamliel-(ii)» False traffic ∧ ¬extended «rabban-shimon-b-gamliel-(ii)» True traffic) ↔ ¬traffic := by
  unfold extended at *
  grind

end Talmud.NeighborRetraction
