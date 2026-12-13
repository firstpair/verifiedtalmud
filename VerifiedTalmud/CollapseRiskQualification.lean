import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 20b:4-5. The baraita excludes structures expected to fall and the answer points to height and riverbank exposure.
MODEL: Test the named exceptions to treating structural soundness as sufficient. Let s denote soundness and h and r the two independent grounds for expecting collapse. Hold other causes absent.
-/
namespace Talmud.CollapseRiskQualification
open Catalog

def test (s h r : Prop) := s ∧ ¬h ∧ ¬r

theorem criterion (s h r : Prop) :
    s ∧ ¬test s h r ↔ s ∧ (h ∨ r) := by
  simp [test] at * <;> grind

theorem boundary (s h r : Prop) :
    test s False r ∧ test s h False ↔ test s h r := by
  simp [test] at * <;> grind

end Talmud.CollapseRiskQualification
