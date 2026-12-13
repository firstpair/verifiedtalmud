import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:3:3. Zeira allows a half-handbreadth gap between two halves.
MODEL: Read as an inclusive maximum, measuring in arbitrary equal ticks. Model the other report's single handbreadth separately.
-/
namespace Talmud.ParallelHalfBeams
open Catalog

def gapOK (v : Person) (gap unit : Nat) := v = «rav-zera» ∧ 2*gap ≤ unit

theorem excess (gap unit : Nat) :
    gap ≤ unit ∧ ¬gapOK «rav-zera» gap unit ↔
    unit/2 < gap ∧ gap ≤ unit := by
  simp [gapOK]; omega

theorem span (gap half : Nat) (h : gapOK «rav-zera» gap (2*half)) :
    half+gap+half ≤ 3*half ∧ (half+gap+half=3*half ↔ gap=half) := by
  simp [gapOK] at h; omega

end Talmud.ParallelHalfBeams
