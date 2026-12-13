import VerifiedTalmud.Catalog

namespace Talmud.TransferEvent
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 7:6:1–2.
MODELING: Lifting or transfer outside the owner’s domain precedes the loss. Mana asks which obligation the exemption concerns. Leave that question and his identity open. -/

def transferEvent (lift : Nat) (exitTime : Nat) (loss : Nat) := lift<loss ∨ exitTime<loss

theorem criterion (lift : Nat) (exitTime : Nat) (loss : Nat) : transferEvent lift exitTime loss ↔ min lift exitTime<loss := by
  unfold transferEvent at *
  grind

theorem consequence (lift : Nat) (exitTime : Nat) (loss : Nat) : ¬transferEvent lift exitTime loss ∧ transferEvent lift exitTime (loss+1) ↔ loss=min lift exitTime := by
  unfold transferEvent at *
  grind

end Talmud.TransferEvent
