import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 86a:4-5. Rabbi Yose includes even the outstanding poor tithe among the grounds barring consumption.
MODEL: In a poor-tithe year assume ordinary first heave, first tithe and poor tithe are the relevant duties. Flags record their completion and b the remaining bar, without conclusions about sanctions.
-/
namespace Talmud.PoorTitheResidualBar
open Catalog

def test (v : Person) (h f p b : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((b ↔ ¬h ∨ ¬f ∨ ¬p))

theorem criterion (h f p : Prop) :
    test «rabbi-yose-b-chalafta» h f p True ∧ test «rabbi-yose-b-chalafta» h f True False ↔ h ∧ f ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (h f p : Prop) (q : test «rabbi-yose-b-chalafta» h f p True) (k : test «rabbi-yose-b-chalafta» True f p False) :
    ¬h ∧ test «rabbi-yose-b-chalafta» h True True True ∧ ¬test «rabbi-yose-b-chalafta» h f True False := by
  simp [test] at * <;> grind

end Talmud.PoorTitheResidualBar
