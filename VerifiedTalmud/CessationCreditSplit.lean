import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 36a:3-6. Rav’s reading requires three periods of cessation across pregnancy and nursing.
MODEL: Study the exact threshold in half-period units with at least one full period on each side as in the examples. Distinguish Levi’s trigger for earning credit from the total credit required.
-/
namespace Talmud.CessationCreditSplit
open Catalog

def test (v : Person) (p n : Nat) := v=«rav» ∧ (2≤p ∧ 2≤n ∧ p+n=6)

theorem criterion (p n : Nat) (h : test «rav» p n) :
    (p=n ∧ n=3) ∨ (p=2 ∧ n=4) ∨ (p=4 ∧ n=2) := by
  simp [test] at * <;> grind

theorem boundary (p n k : Nat) (h : test «rav» p n) :
    test «rav» (p+k) (n-k) ↔ k+2≤n := by
  simp [test] at * <;> grind

end Talmud.CessationCreditSplit
