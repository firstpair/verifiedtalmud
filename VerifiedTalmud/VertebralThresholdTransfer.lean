import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52b:1. Rav Yehuda transmits Samuel’s transfer of the two schools’ missing-vertebra thresholds.
MODEL: Within this isolated test the first switch selects the two-vertebra threshold. The same comparison is applied to both legal domains without identifying school names with individual persons.
-/
namespace Talmud.VertebralThresholdTransfer
open Catalog

def test (v w : Person) (s : Prop) (n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (2≤n ∨ ¬s ∧ 1≤n)

theorem criterion (n : Nat) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False n ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True n ↔ n=1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s : Prop) (n : Nat) (q : test «rav-yehudah-b-yechezkel» «shmuel-(amora)» s n) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» True (n+1) ∧ test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False n := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.VertebralThresholdTransfer
