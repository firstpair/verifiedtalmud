import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 70b:3-5. Rav Ashi distinguishes sufficient income for major needs from an unmet smaller expense.
MODEL: Use common units, add the previously forgone items after the vow and isolate the shortfall for the intermediary.
-/
namespace Talmud.MinorNeedsShortfall
open Catalog

def test (v : Person) (i m s x : Nat) := v=«rav-ashi» ∧ (m≤i ∧ i<m+s ∧ x=m+s-i)

theorem criterion (i m s x : Nat) (h : test «rav-ashi» i m s x) :
    0<x ∧ x≤s ∧ (x=s ↔ i=m) := by
  simp [test] at * <;> grind

theorem boundary (i m s x k : Nat) (h : test «rav-ashi» i m s x) :
    test «rav-ashi» (i+k) m s (x-k) ↔ k<x := by
  simp [test] at * <;> grind

end Talmud.MinorNeedsShortfall
