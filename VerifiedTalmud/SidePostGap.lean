import VerifiedTalmud.Catalog

namespace Talmud.SidePostGap
open Catalog

/- SOURCE: Eruvin 9a:15–16.
MODELING: Use positive ticks per handbreadth. The dispute concerns the merger of successive side posts, distinct from the rule for carrying between posts. -/

def wide (p : Person) (gap : Nat) (unit : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ gap<4*unit

def narrow (gap : Nat) (unit : Nat) := gap<3*unit

theorem disputeInterval (gap : Nat) (unit : Nat) : wide «rabban-shimon-b-gamliel-(ii)» gap unit ∧ ¬narrow gap unit ↔ 3*unit≤gap ∧ gap<4*unit := by
  unfold wide narrow at *
  grind

theorem lastTick (unit : Nat) : 0<unit → wide «rabban-shimon-b-gamliel-(ii)» (4*unit-1) unit ∧ ¬narrow (4*unit-1) unit := by
  unfold wide narrow at *
  grind

end Talmud.SidePostGap
