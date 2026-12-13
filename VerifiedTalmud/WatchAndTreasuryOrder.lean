import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:7. The precedence list places the watch head before the clan head, then the executive officer, then the treasurer.
MODEL: Use smaller integer ranks for earlier priority. Model only these four adjacent comparisons as a strict chain.
-/
namespace Talmud.WatchAndTreasuryOrder
open Catalog

def test (a b c d : Nat) := a<b ∧ b<c ∧ c<d

theorem criterion (a b c d : Nat) (h : test a b c d) :
    a+3≤d ∧ (a+3=d ↔ b=a+1 ∧ c=b+1 ∧ d=c+1) := by
  simp [test] at * <;> grind

theorem boundary (a b c d k : Nat) (h : test a b c d) :
    test a (b+k) (c+k) d ↔ k<d-c := by
  simp [test] at * <;> grind

end Talmud.WatchAndTreasuryOrder
