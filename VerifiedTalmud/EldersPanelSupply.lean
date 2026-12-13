import VerifiedTalmud.Catalog

namespace Talmud.EldersPanelSupply
open Catalog

/- SOURCE: Sanhedrin 2a:6.
MODELING: Test the ability to select an exact panel from available judges for the elders procedure. Extra judges need not sit. -/

def three (p : Person) (judges : Nat) := p=«shimon-bar-yochai» ∧ 3≤judges

def five (p : Person) (judges : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 5≤judges

theorem scarcityBand (judges : Nat) : three «shimon-bar-yochai» judges ∧ ¬five «rabbi-yehudah-b-ilai» judges ↔ judges=3 ∨ judges=4 := by
  unfold three five at *
  grind

theorem recruitmentMargin (judges : Nat) : three «shimon-bar-yochai» judges → five «rabbi-yehudah-b-ilai» (judges+2) ∧ (five «rabbi-yehudah-b-ilai» (judges+1) ↔ 3<judges) := by
  unfold three five at *
  grind

end Talmud.EldersPanelSupply
