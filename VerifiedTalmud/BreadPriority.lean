import VerifiedTalmud.Catalog

namespace Talmud.BreadPriority
open Catalog

/- SOURCE: Horayot 13a:7.
MODELING: Use separate chronological coordinates for each festival’s pair. No priority between services on different days is assumed. -/

def ordered (omer : Nat) (lamb : Nat) (loaves : Nat) (sheep : Nat) := omer<lamb ∧ loaves<sheep

theorem spacingBound (omer : Nat) (lamb : Nat) (loaves : Nat) (sheep : Nat) : ordered omer lamb loaves sheep → omer+loaves+2≤lamb+sheep ∧ (omer+loaves+2=lamb+sheep → omer+1=lamb ∧ loaves+1=sheep) := by
  unfold ordered at *
  grind

theorem sharedDelay (omer : Nat) (lamb : Nat) (loaves : Nat) (sheep : Nat) : ordered omer lamb loaves sheep → ∀ n : Nat, ordered (omer+n) lamb (loaves+n) sheep ↔ n<min (lamb-omer) (sheep-loaves) := by
  unfold ordered
  intro h n
  omega

end Talmud.BreadPriority
