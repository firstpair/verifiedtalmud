import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 8:8:1-2. The Mishnah bars collection at fifty zuz engaged in trade and the discussion contrasts two hundred idle.
MODEL: Compare the two stated benchmarks without assigning a yield to capital. Test eligibility below each benchmark solely as an arithmetic reconstruction.
-/
namespace Talmud.WorkingZuzComparison
open Catalog

def test (t : Prop) (x : Nat) := (t ∧ x<50) ∨ (¬t ∧ x<200)

theorem criterion (x : Nat) :
    test False x ∧ ¬test True x ↔ 50≤x ∧ x<200 := by
  simp [test] at * <;> grind

theorem boundary (x : Nat) :
    test True x ↔ test False (4*x) := by
  simp [test] at * <;> grind

end Talmud.WorkingZuzComparison
