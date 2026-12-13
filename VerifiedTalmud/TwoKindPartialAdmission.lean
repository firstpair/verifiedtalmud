import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 39b:17-18. Samuel’s wheat and barley case answers the objection to an admission of one of two monetary kinds.
MODEL: Fix exactly two claimed kinds and adequate amounts. Count admission of one whole kind and denial of the other. Exclude partial quantities within a kind.
-/
namespace Talmud.TwoKindPartialAdmission
open Catalog

def test (v : Person) (a b : Prop) := v=«shmuel-(amora)» ∧ ((a ∧ ¬b ∨ b ∧ ¬a))

theorem criterion (a b : Prop) :
    test «shmuel-(amora)» a b ↔ test «shmuel-(amora)» (¬a) (¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : test «shmuel-(amora)» a b) :
    ¬test «shmuel-(amora)» (¬a) b ∧ ¬test «shmuel-(amora)» a (¬b) := by
  simp [test] at * <;> grind

end Talmud.TwoKindPartialAdmission
