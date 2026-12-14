import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 17b:3-6. Rav Ashi’s distinction relies on invalidation of service and the response limits the analogy to the sanction.
MODEL: Analyze the parenthesized response as a possible reading. Assume shared sanction and test whether that alone requires identical preventive decrees.
-/
namespace Talmud.LimitedPenaltyAnalogy
open Catalog

def test (v : Person) (i d p : Prop) := v=«rav-ashi» ∧ ((d ↔ i) ∧ (p → i))

theorem criterion (d p : Prop) :
    test «rav-ashi» False d p ↔ ¬d ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (i d : Prop) :
    test «rav-ashi» i d True ∧ test «rav-ashi» i d False ↔ i ∧ d := by
  simp [test] at * <;> grind

end Talmud.LimitedPenaltyAnalogy
