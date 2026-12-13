import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 10b:17-20. Abaye reasons that assigning the carcass to the payer would make the extra words unnecessary.
MODEL: Assume the two assignments are exclusive and the extra clause has independent work.
-/
namespace Talmud.SurplusClauseArgument
open Catalog

def test (v : Person) (i p r : Prop) := v=«abaye» ∧ ((i ↔ ¬p) ∧ (p → r))

theorem criterion (i p r : Prop) (h : test «abaye» i p r) (q : ¬r) :
    i ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test «abaye» i (¬i) r ∧ ¬i ↔ ¬i ∧ r := by
  simp [test] at * <;> grind

end Talmud.SurplusClauseArgument
