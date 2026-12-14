import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 28b:16. Rabbi Zeira reports a seven-clean-day practice even after a tiny finding.
MODEL: Count consecutive clean days after the latest relevant finding. Do not model medical criteria or independent obligations.
-/
namespace Talmud.SevenCleanRun
open Catalog

def test (v : Person) (l d : Nat) := v=«rav-zera» ∧ (l+7≤d)

theorem criterion (l d x : Nat) (h : test «rav-zera» l d) :
    test «rav-zera» (l+x) d ↔ x≤d-l-7 := by
  simp [test] at * <;> grind

theorem boundary (l d x : Nat) (h : l≤d) (k : ¬test «rav-zera» l d) :
    test «rav-zera» l (d+x) ↔ 7-(d-l)≤x ∧ 0<x := by
  simp [test] at * <;> grind

end Talmud.SevenCleanRun
