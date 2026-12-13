import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 13b:17. The Mishnah judges a round beam by a three-handbreadth circumference per handbreadth of width.
MODEL: Use the stated conventional ratio in integer subunits to test a required width w. This is the textual measuring convention rather than an exact geometrical identity.
-/
namespace Talmud.RoundBeamMeasure
open Catalog

def test (c w : Nat) := 3*w≤c

theorem criterion (c w : Nat) :
    test c w ∧ ¬test c (w+1) ↔ c/3=w := by
  simp [test] at * <;> omega

theorem boundary (c w k : Nat) (_q : ¬test c w) :
    test (c+k) w ↔ 3*w-c≤k := by
  simp [test] at * <;> omega

end Talmud.RoundBeamMeasure
