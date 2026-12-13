import VerifiedTalmud.Catalog

namespace Talmud.SmallTownAddition
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:1:8.
MODELING: Aha reports the Hiyya and Bar Kappara dispute without assigning the individual sides. Compare the two ceilings for a small town. -/

def dispute (a b : Person) (core added : Nat) := a=«rabbi-chiyya» ∧ b=«bar-kappara» ∧ ((added≤2000) ↔ ¬(added≤core))

def small (core : Nat) := core≤2000

theorem exactDivergence (core : Nat) (added : Nat) : small core → (dispute «rabbi-chiyya» «bar-kappara» core added ↔ core<added ∧ added≤2000) := by
  unfold dispute small at *
  grind

theorem lastTownWithAGap (core : Nat) : dispute «rabbi-chiyya» «bar-kappara» core (core+1) ↔ core<2000 := by
  unfold dispute at *
  grind

end Talmud.SmallTownAddition
