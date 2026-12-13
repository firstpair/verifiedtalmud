import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 118b:19. One version of Rav Hisda distinguishes four from a small flock and five from a large flock.
MODEL: Read as minimum purchase sizes with sufficient stock for the proposed purchase. Keep the alternative four out of five version separate and do not set a numerical cutoff for herd size.
-/
namespace Talmud.ShepherdFlockThreshold
open Catalog

def test (v : Person) (l : Prop) (x n : Nat) := v=«rav-chisda» ∧ (n≤x ∧ ((l ∧ 5≤n) ∨ (¬l ∧ 4≤n)))

theorem criterion (x n : Nat) :
    (test «rav-chisda» False x n ∧ ¬test «rav-chisda» True x n) ↔ 4≤x ∧ n=4 := by
  simp [test] at * <;> grind

theorem boundary (x n : Nat) (h : test «rav-chisda» False x n) :
    test «rav-chisda» True x (n+1) ↔ n<x := by
  simp [test] at * <;> grind

end Talmud.ShepherdFlockThreshold
