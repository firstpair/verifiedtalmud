import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:2:5. Rabbi Ammi questions extending Rabbi Yose’s comparison of dried flesh to other forms of decay.
MODEL: Compare two proposed extensions, excluding liquefied material n or bone dust b. Test against the reported existence of the first and the reply distinguishing bones from flesh. Variables e and f select the respective extension.
-/
namespace Talmud.BoneDecayRestriction
open Catalog

def test (v w : Person) (e f n b : Prop) := v=«rabbi-yose-b-chalafta» ∧ w=«rabbi-ammi» ∧ ((e → ¬n) ∧ (f → ¬b))

theorem criterion (e f : Prop) :
    test «rabbi-yose-b-chalafta» «rabbi-ammi» e f True True ↔ ¬e ∧ ¬f := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-ammi»] at * <;> grind

theorem boundary (e f : Prop) :
    test «rabbi-yose-b-chalafta» «rabbi-ammi» e f True False ∧ ¬test «rabbi-yose-b-chalafta» «rabbi-ammi» e f True True ↔ ¬e ∧ f := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-ammi»] at * <;> grind

end Talmud.BoneDecayRestriction
