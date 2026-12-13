import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:1:7. Rabbi Hiyya’s distinction between an eligible and disqualified wife is applied to the two men in the return case.
MODEL: Track the two permissions to incur impurity by the same wife-status rule. Hold all other prerequisites fixed and do not infer eligibility merely from a ceremony.
-/
namespace Talmud.SpousalMourningStatus
open Catalog

def test (v : Person) (a b x y : Prop) := v=«rabbi-chiyya» ∧ ((x ↔ a) ∧ (y ↔ b))

theorem criterion (a b x y : Prop) (q : test «rabbi-chiyya» a b x y) :
    ¬x ∧ ¬y ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Prop) (q : test «rabbi-chiyya» a b x y) :
    test «rabbi-chiyya» (¬a) b (¬x) y ∧ ¬test «rabbi-chiyya» (¬a) b x y := by
  simp [test] at * <;> grind

end Talmud.SpousalMourningStatus
