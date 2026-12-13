import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 27b:17-18. Abaye proposes fish as the difference between ground nourishment and terrestrial origin. The classification is challenged.
MODEL: Hold reproduction fixed. Compare the proposed readings conditionally, without asserting the disputed classification.
-/
namespace Talmud.FishDistinction
open Catalog

def test (v : Person) (nourished terrestrial : Prop) := v=«abaye» ∧ nourished ∧ ¬terrestrial

theorem origin (n t : Prop) (h : ¬t) :
    test «abaye» n t ↔ n := by
  simp [test] at * <;> grind

theorem counter (n : Prop) :
    ¬test «abaye» n n ∧ (test «abaye» n False ↔ n) := by
  simp [test] at * <;> grind

end Talmud.FishDistinction
