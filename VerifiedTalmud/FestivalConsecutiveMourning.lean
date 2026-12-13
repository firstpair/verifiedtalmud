import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:1:15. Rav Hisda invokes a festival to reconcile the opposing reports, while successive mourning raises a counterexample.
MODEL: For a person in the listed class distinguish a full haircut from limited relief in consecutive mournings. Assume a festival permits the first and successive mourning alone only the second. This compares the proposed readings.
-/
namespace Talmud.FestivalConsecutiveMourning
open Catalog

def test (v : Person) (f c l : Prop) := v=«rav-chisda» ∧ (f ∨ c ∧ l)

theorem criterion (f c : Prop) :
    test «rav-chisda» f c True ∧ ¬test «rav-chisda» f c False ↔ c ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (c l : Prop) :
    test «rav-chisda» False c l ↔ test «rav-chisda» False c True ∧ test «rav-chisda» False True l := by
  simp [test] at * <;> grind

end Talmud.FestivalConsecutiveMourning
