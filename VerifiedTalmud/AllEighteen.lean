import VerifiedTalmud.Catalog

namespace Talmud.AllEighteen
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:2:4.
MODELING: Use Joshua ben Levi’s count in the correspondence, counting distinct parts reached. No anatomical claim. -/

def partitionRule (p : Person) (bent : Nat) (remaining : Nat) := p=«rabbi-yehoshua-b-levi» ∧ bent+remaining=18

theorem missedPart (bent : Nat) (remaining : Nat) : partitionRule «rabbi-yehoshua-b-levi» bent remaining → (bent<18 ↔ 0<remaining) := by
  unfold partitionRule at *
  grind

theorem lastStep (bent : Nat) (remaining : Nat) : partitionRule «rabbi-yehoshua-b-levi» bent remaining → (bent+1=18 ↔ bent=17 ∧ remaining=1) := by
  unfold partitionRule at *
  grind

end Talmud.AllEighteen
