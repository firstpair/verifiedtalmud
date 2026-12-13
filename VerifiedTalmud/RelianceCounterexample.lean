import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 16a:15-17. Rava distinguishes reliance on a seller expected to secure title from reliance on an uncertain inheritance or catch.
MODEL: Test when the analogy fails on the proposed reliance dimension alone.
-/
namespace Talmud.RelianceCounterexample
open Catalog

def test (v : Person) (title future : Prop) := v=«rava» ∧ title ∧ ¬future

theorem same (r : Prop) :
    ¬test «rava» r r := by
  simp [test] at * <;> grind

theorem alternatives (t x y : Prop) :
    test «rava» t (x ∨ y) ↔ test «rava» t x ∧ test «rava» t y := by
  simp [test] at * <;> grind

end Talmud.RelianceCounterexample
