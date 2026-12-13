import VerifiedTalmud.Catalog

namespace Talmud.ChildWalking
open Catalog

/- SOURCE: Shabbat 128b:3.
MODELING: Judah allows support while the child steps, excluding dragging. Count only outings composed of full alternating pairs, an optional final step and possible dragging episodes. -/

def childWalking (p : Person) (pairs : Nat) (remaining : Nat) (dragged : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<2*pairs+remaining ∧ remaining≤1 ∧ dragged=0)

theorem criterion (remaining : Nat) (dragged : Nat) : childWalking «rabbi-yehudah-b-ilai» 0 remaining dragged ↔ remaining=1 ∧ dragged=0 := by
  unfold childWalking at *
  grind

theorem consequence (pairs : Nat) (remaining : Nat) (dragged : Nat) : 0<pairs → remaining≤1 → (childWalking «rabbi-yehudah-b-ilai» pairs remaining dragged ↔ dragged=0) := by
  unfold childWalking at *
  grind

end Talmud.ChildWalking
