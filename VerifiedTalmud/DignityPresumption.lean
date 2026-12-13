import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 11a:6-8. Rabbi Zeira answers Abaye by distinguishing knowing acceptance from unseen or delegated acceptance.
MODEL: Fix a one-dinar offer, below a personal expectation. Track only whether the presumption of insistence applies, not legal validity.
-/
namespace Talmud.DignityPresumption
open Catalog

def test (v : Person) (seen personal : Prop) := v=«rav-zera» ∧ (¬seen ∨ ¬personal)

theorem rebuttal (s p : Prop) :
    ¬test «rav-zera» s p ↔ s ∧ p := by
  simp [test] at * <;> grind

theorem separateReports :
    ∃ s p x y : Prop, test «rav-zera» s p ∧ test «rav-zera» x y ∧ ¬test «rav-zera» (s ∨ x) (p ∨ y) := by
  exact ⟨True,False,False,True,by simp [test]⟩

end Talmud.DignityPresumption
