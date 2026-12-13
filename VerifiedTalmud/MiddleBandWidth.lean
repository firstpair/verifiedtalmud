import VerifiedTalmud.Catalog

namespace Talmud.MiddleBandWidth
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 8:3:7.
MODELING: Use positive integer ticks per handbreadth on the small dimension. Compare Jeremiah's lower and upper exclusions, keeping the other dimension on its own scale in cubits. -/

def band (p : Person) (small : Nat) (scale : Nat) := p=«rabbi-yirmeyah» ∧ 3*scale≤small ∧ small<4*scale

def permitted (small : Nat) (large : Nat) (scale : Nat) := small<3*scale ∨ (small<4*scale ∧ large≤10)

theorem sensitiveBand (small : Nat) (scale : Nat) : band «rabbi-yirmeyah» small scale ↔ permitted small 10 scale ∧ ¬permitted small 11 scale := by
  unfold band permitted at *
  grind

theorem integralResolution (small : Nat) (scale : Nat) : scale>0 → (band «rabbi-yirmeyah» small 1 ↔ small=3) ∧ band «rabbi-yirmeyah» (4*scale-1) scale := by
  unfold band at *
  grind

end Talmud.MiddleBandWidth
