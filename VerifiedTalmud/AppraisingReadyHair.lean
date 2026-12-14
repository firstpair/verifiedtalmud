import VerifiedTalmud.Catalog

namespace Talmud.AppraisingReadyHair
open Catalog

/- SOURCE: Sanhedrin 15a:9–10.
MODELING: Treat the ready hair as legally detached or still attached. Use Shimon ben Gamliel's separate treatment as evidence for the former, conditionally on extending that classification to valuation. -/

def valuation (judges : Nat) (detached : Prop) := (detached ∧ judges=3) ∨ (¬detached ∧ judges=10)

def transfer (p : Person) (detached : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ detached

theorem effectOfExtendingThePrecedent (judges : Nat) (detached : Prop) : valuation judges detached → transfer «rabban-shimon-b-gamliel-(ii)» detached → judges+7=10 := by
  unfold valuation transfer at *
  grind

theorem recoveringStatus (judges : Nat) (detached : Prop) : valuation judges detached → (judges<4 ↔ detached) ∧ (4≤judges ↔ ¬detached) := by
  unfold valuation at *
  grind

end Talmud.AppraisingReadyHair
