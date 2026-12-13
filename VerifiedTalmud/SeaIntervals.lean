import VerifiedTalmud.Catalog

namespace Talmud.SeaIntervals
open Catalog

/- SOURCE: Bava Batra 73b:6.
MODELING: Treat the voyage as narrative. Assume each full day and night together span n kettle intervals at the stated pace and the fish moves in the opposite direction. No empirical speed claim. -/

def span (reporter rate : Person) (n fish length : Nat) := reporter=«rabbah-bar-bar-chanah» ∧ rate=«rav-dimi» ∧ length=3*(60*n)+fish

theorem excess (n f l : Nat) (h : span «rabbah-bar-bar-chanah» «rav-dimi» n f l) : 180*n<l ↔ 0<f := by
  unfold span at *
  grind

theorem trade (n a b l : Nat) (h : span «rabbah-bar-bar-chanah» «rav-dimi» n a l) (k : span «rabbah-bar-bar-chanah» «rav-dimi» (n+1) b l) : a=b+180 := by
  unfold span at *
  grind

end Talmud.SeaIntervals
