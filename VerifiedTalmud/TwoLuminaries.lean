import VerifiedTalmud.Catalog

namespace Talmud.TwoLuminaries
open Catalog

/- SOURCE: Chullin 60b:2.
MODELING: Represent Shimon ben Pazi's resolution by distinguishing the initial and final comparison. Use an abstract common magnitude with the sun held fixed. These are relative descriptions in the narrative. -/

def initial (p : Person) (sun : Nat) (initialMoon : Nat) := p=«rabbi-shimon-b-pazzi» ∧ initialMoon=sun

def change (initialMoon : Nat) (finalMoon : Nat) (loss : Nat) := initialMoon=finalMoon+loss

theorem distinguishingStages (sun : Nat) (initialMoon : Nat) (finalMoon : Nat) (loss : Nat) : initial «rabbi-shimon-b-pazzi» sun initialMoon → change initialMoon finalMoon loss → (finalMoon<sun ↔ 0<loss) := by
  unfold initial change at *
  grind

theorem uniquenessOfTheDecrease (a : Nat) (b c d e f : Nat) : initial «rabbi-shimon-b-pazzi» a b → initial «rabbi-shimon-b-pazzi» a c → change b d e → change c d f → e=f := by
  unfold initial change at *
  grind

end Talmud.TwoLuminaries
