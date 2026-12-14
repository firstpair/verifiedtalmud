import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84a:3. Abaye’s account refers twice to the same twelve months.
MODEL: Compare two time references in the narrative using a common starting point, without endorsing any treatment or claiming efficacy.
-/
namespace Talmud.ParallelYearIntervals
open Catalog

def test (v : Person) (s x y : Nat) := v=«abaye» ∧ (x=s+12 ∧ y=s+12)

theorem criterion (s x y t : Nat) (q : test «abaye» s x y) (r : s≤t) :
    (t<x ↔ t-s<12) ∧ (x-t=y-t) := by
  simp [test] at * <;> grind

theorem boundary (s x y k : Nat) (q : test «abaye» s x y) :
    test «abaye» k x y ↔ x≥12 ∧ k=x-12 := by
  simp [test] at * <;> grind

end Talmud.ParallelYearIntervals
