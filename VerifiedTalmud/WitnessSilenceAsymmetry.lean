import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27b:11-12. Rav Hisda’s response distinguishes initial silence under intimidation from false testimony.
MODEL: Test the stated presumption that a witness will not both withhold the truth and lie. Keep nonappearance for another reason distinct.
-/
namespace Talmud.WitnessSilenceAsymmetry
open Catalog

def test (v : Person) (f l s : Prop) := v=«rav-chisda» ∧ (¬(f ∧ l) ∧ (f → s))

theorem criterion (f l s : Prop) (h : test «rav-chisda» f l s) (q : f) :
    s ∧ ¬l ∧ ¬test «rav-chisda» f True s := by
  simp [test] at * <;> grind

theorem boundary (l s : Prop) :
    test «rav-chisda» False l s ∧ ¬test «rav-chisda» True l s ↔ l ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.WitnessSilenceAsymmetry
