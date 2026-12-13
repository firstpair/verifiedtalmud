import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 13b:15-16. Rabbi Judah keeps the width requirement but relaxes the strength test for the alley beam.
MODEL: Measure width in half-handbreadths. Use the one-handbreadth minimum and separate physical ability to hold the half-brick, without adding its entire width to the stated minimum.
-/
namespace Talmud.BeamWidthStrengthSplit
open Catalog

def test (v : Person) (b s : Prop) (x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (2≤x ∧ (b ∨ s))

theorem criterion (s : Prop) (x : Nat) :
    test «rabbi-yehudah-b-ilai» True s x ∧ ¬test «rabbi-yehudah-b-ilai» False s x ↔ 2≤x ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (x : Nat) (h : ¬test «rabbi-yehudah-b-ilai» True s x) :
    test «rabbi-yehudah-b-ilai» False s (x+1) ↔ s ∧ x=1 := by
  simp [test] at * <;> grind

end Talmud.BeamWidthStrengthSplit
