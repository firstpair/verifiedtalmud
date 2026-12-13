import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:1. Rabban Gamliel transmits the comparison of a surviving root to a needle.
MODEL: Use a positive threshold in common units and track a single root through further loss.
-/
namespace Talmud.NeedleRootThreshold
open Catalog

def test (v : Person) (t r : Nat) := v=«rabban-gamliel» ∧ (0<t ∧ t≤r)

theorem criterion (t r k : Nat) (h : test «rabban-gamliel» t r) :
    test «rabban-gamliel» t (r-k) ↔ k≤r-t := by
  simp [test] at * <;> grind

theorem boundary (t r : Nat) :
    test «rabban-gamliel» t r ∧ ¬test «rabban-gamliel» t (r-1) ↔ 0<t ∧ r=t := by
  simp [test] at * <;> grind

end Talmud.NeedleRootThreshold
