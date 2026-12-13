import VerifiedTalmud.Catalog

namespace Talmud.ChannelBanks
open Catalog

/- SOURCE: Bava Batra 99b:4–5.
MODELING: Measure widths in half cubits under Shmuel’s report. Compare banks on the two channel sizes and distinguish the two versions of his separate ruling about their cultivation. -/

def width (p : Person) (large : Bool) :=
  if p=«shmuel-(amora)» then (if large then 4 else 2) else 0
def permits (transmitter : Person) (trees : Prop) := trees ∨ transmitter=«rav-yehudah-b-yechezkel»

theorem doubleWidth : width «shmuel-(amora)» true + 2 + 2 = 2*(width «shmuel-(amora)» false + 1 + 1) := by
  unfold width; decide

theorem mixed (n k : Nat) (h : k≤n) : k*(width «shmuel-(amora)» true+4)+(n-k)*(width «shmuel-(amora)» false+2)=4*n+4*k := by
  simp [width]; omega

theorem different (t : Prop) : (permits «rav-yehudah-b-yechezkel» t ∧ ¬permits «rav-nachman-b-yaakov» t) ↔ ¬t := by
  have h : «rav-nachman-b-yaakov» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold permits; grind

end Talmud.ChannelBanks
