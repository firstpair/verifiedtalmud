import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:9. Rabbi Pinhas describes three and a half years of study before work in Galilee with the southern survey interrupted.
MODEL: Use half-year units for study and the available interval. Let g and s be positive requirements for the subsequent two surveys done in sequence. Do not impute either duration to the source.
-/
namespace Talmud.GalileeStudyInterval
open Catalog

def test (v : Person) (g s n : Nat) := v=«rabbi-pinchas» ∧ (0<g ∧ 7+g≤n ∧ n<7+g+s)

theorem criterion (g s n : Nat) (h : test «rabbi-pinchas» g s n) :
    0<s ∧ n≥8 ∧ n-(7+g)<s := by
  simp [test] at * <;> grind

theorem boundary (g s n k : Nat) (h : test «rabbi-pinchas» g s n) :
    ¬test «rabbi-pinchas» g s (n+k) ↔ 7+g+s-n≤k := by
  simp [test] at * <;> grind

end Talmud.GalileeStudyInterval
