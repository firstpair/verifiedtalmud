import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 86a:5. The Sura transmission names Rav Hisda for the qualification on pulling movable goods.
MODEL: Allow lifting generally and contrast pulling alone for goods normally lifted with pulling for other movables. Keep Pumbedita’s alternative attributions separate.
-/
namespace Talmud.MovableLiftingException
open Catalog

def test (v : Person) (n l p : Prop) := v=«rav-chisda» ∧ (l ∨ ¬n ∧ p)

theorem criterion (l p : Prop) :
    test «rav-chisda» False l p ∧ ¬test «rav-chisda» True l p ↔ p ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (n l p : Prop) :
    ¬test «rav-chisda» n l p ∧ test «rav-chisda» n l True ↔ ¬n ∧ ¬l ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.MovableLiftingException
