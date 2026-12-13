import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 116b:13-17. Rav Huna’s statement is read as wherever the camp is, preserving its designation while it travels.
MODEL: Compare a translated camp interval with a fixed-site interpretation. Assume a nonnegative displacement and constant width.
-/
namespace Talmud.MovingCampBoundary
open Catalog

def test (v : Person) (width move place : Nat) := v=«rav-huna» ∧ move≤place ∧ place≤move+width

theorem criterion (w m p : Nat) :
    test «rav-huna» w m p ∧ ¬test «rav-huna» w 0 p ↔ m≤p ∧ w<p ∧ p≤m+w := by
  simp [test] at * <;> grind

theorem boundary (w m p : Nat) :
    test «rav-huna» w m (p+m) ↔ test «rav-huna» w 0 p := by
  simp [test] at * <;> grind

end Talmud.MovingCampBoundary
