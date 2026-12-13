import VerifiedTalmud.Catalog

namespace Talmud.TempleMotionCounts
open Catalog

/- SOURCE: Menachot 61a:5–8.
MODELING: Count instances in the three classes listed in this selection. The omer and jealousy offering require both acts. The first class needs only waving, the last neither. No additional class considered. -/

def register (both : Nat) (waveOnly : Nat) (waves : Nat) (approaches : Nat) := waves=both+waveOnly ∧ approaches=both

def population (both : Nat) (waveOnly : Nat) (neither : Nat) := both+waveOnly+neither

theorem distinctCounts (both : Nat) (waveOnly : Nat) (waves : Nat) (approaches : Nat) : register both waveOnly waves approaches → approaches≤waves ∧ waves-approaches=waveOnly := by
  unfold register at *
  grind

theorem doubleCounting (both : Nat) (waveOnly : Nat) (neither : Nat) (waves : Nat) (approaches : Nat) : register both waveOnly waves approaches → (waves+approaches=population both waveOnly neither ↔ both=neither) := by
  unfold register population at *
  grind

end Talmud.TempleMotionCounts
