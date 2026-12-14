import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 73a:6-7. Rava defends his second permission as adding a choice and the conclusion attributes its ground to Rabbi Yose.
MODEL: Use the priestly daughter and mamzeret permissions for the convert as independent routes. Flags mark availability of each and application of the second permission.
-/
namespace Talmud.IndependentMarriagePermissions
open Catalog

def test (v w : Person) (a b p : Prop) := v=«rava» ∧ w=«rabbi-yose-b-chalafta» ∧ (a ∨ b ∧ p)

theorem criterion (a b : Prop) :
    test «rava» «rabbi-yose-b-chalafta» a b True ∧ ¬test «rava» «rabbi-yose-b-chalafta» a b False ↔ b ∧ ¬a := by
  simp [test,«rava»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b : Prop) :
    test «rava» «rabbi-yose-b-chalafta» a b True ∧ test «rava» «rabbi-yose-b-chalafta» (¬a) (¬b) True ↔ ¬(a ↔ b) := by
  simp [test,«rava»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.IndependentMarriagePermissions
