import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:6:4. Rabbi Jonah transmits a position tested by distinguishing two legal aspects, followed by a difference between household recipients.
MODEL: Model the final rationale as requiring eligibility in one aspect m for wives and both m and f for dependents. These are the passage’s legal categories and not a biological model.
-/
namespace Talmud.SeparateEligibilityAspects
open Catalog

def test (v : Person) (m f x y : Prop) := v=«rabbi-yonah» ∧ ((x ↔ m) ∧ (y ↔ m ∧ f))

theorem criterion (m f x y : Prop) (q : test «rabbi-yonah» m f x y) :
    (y → x) ∧ (x ∧ ¬y ↔ m ∧ ¬f) := by
  simp [test] at * <;> grind

theorem boundary (m f x y : Prop) (q : test «rabbi-yonah» m f x y) :
    test «rabbi-yonah» m (¬f) x y ↔ ¬x := by
  simp [test] at * <;> grind

end Talmud.SeparateEligibilityAspects
