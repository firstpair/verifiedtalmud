import VerifiedTalmud.Catalog

namespace Talmud.RoofAndDoorway
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 4:1:3.
MODELING: Compare the plain reading of Yehuda's doorway example with the final insistence on a ten-handbreadth railing. Use only these two markers. Other surrounding structures are unresolved. -/

def broad (p : Person) (height : Nat) (doorway : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (doorway ∨ height≥10)

def strict (height : Nat) := height≥10

theorem contestedRoof (height : Nat) (doorway : Prop) : broad «rabbi-yehudah-b-ilai» height doorway ∧ ¬strict height ↔ doorway ∧ height<10 := by
  unfold broad strict at *
  grind

theorem raisingTheRailing (height : Nat) (doorway : Prop) : (¬(broad «rabbi-yehudah-b-ilai» height doorway ↔ broad «rabbi-yehudah-b-ilai» (height+1) doorway) ↔ height=9 ∧ ¬doorway) ∧ (¬(strict height ↔ strict (height+1)) ↔ height=9) := by
  unfold broad strict at *
  grind

end Talmud.RoofAndDoorway
