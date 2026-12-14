import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 67a:9-11. The death in a courtyard reduces the required actions from two to one.
MODEL: Assume a nonnegative bound on the number of actions allowed. Do not identify which Hamnuna opposes renunciation or treat this rationale as settled.
-/
namespace Talmud.CourtyardActionCount
open Catalog

def test (b n : Nat) := n≤b

theorem criterion (b : Nat) :
    test b 1 ∧ ¬test b 2 ↔ b=1 := by
  simp [test] at * <;> grind

theorem boundary (b n : Nat) (h : test b 2) :
    test b (n+2) ↔ n≤b-2 := by
  simp [test] at * <;> grind

end Talmud.CourtyardActionCount
