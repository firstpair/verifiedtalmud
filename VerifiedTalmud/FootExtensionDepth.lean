import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 103a:11-12. The chalitza reading includes what is above the foot but not the next level.
MODEL: Number the foot as zero and move up by one per level. Contrast pilgrimage requiring the foot with the textual extension for chalitza.
-/
namespace Talmud.FootExtensionDepth
open Catalog

def test (c : Prop) (n : Nat) := n=0 ∨ c ∧ n=1

theorem criterion (n : Nat) :
    test True n ∧ ¬test False n ↔ n=1 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (h : test True n) :
    test True (n+k) ↔ k≤1-n := by
  simp [test] at * <;> grind

end Talmud.FootExtensionDepth
