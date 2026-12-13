import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 84a:2-3. Shimon bar Yoḥai invokes equal justice to argue for monetary redress. The objection allows an exemption for impossibility.
MODEL: Compare universal coverage with one common feasibility condition, leaving the alternative procedure abstract.
-/
namespace Talmud.UniformJudgmentObjection
open Catalog

def test (v : Person) (conditional possible : Prop) := v=«shimon-bar-yochai» ∧ (¬conditional ∨ possible)

theorem criterion (a b : Prop) :
    test «shimon-bar-yochai» False a ∧ test «shimon-bar-yochai» False b ∧ ¬(test «shimon-bar-yochai» True a ↔ test «shimon-bar-yochai» True b) ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (test «shimon-bar-yochai» True a ↔ test «shimon-bar-yochai» True b) ∧ ¬(test «shimon-bar-yochai» True a ∧ test «shimon-bar-yochai» True b) ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.UniformJudgmentObjection
