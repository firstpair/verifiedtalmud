import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 39a:2. Rabbi Zeira reports Rav Hisda’s support for silence during public reading even for legal discussion.
MODEL: After opening the scroll, distinguish ordinary conversation and halakhic conversation. Model the stated silence duty alone, not every possible form of participation.
-/
namespace Talmud.ScrollSilenceScope
open Catalog

def test (v w : Person) (o h d : Prop) := v=«rav-zera» ∧ w=«rav-chisda» ∧ (o → ¬h ∧ ¬d)

theorem criterion (o h d : Prop) :
    test «rav-zera» «rav-chisda» o False d ∧ ¬test «rav-zera» «rav-chisda» o h d ↔ o ∧ h ∧ ¬d := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> grind

theorem boundary (o h d : Prop) (q : ¬test «rav-zera» «rav-chisda» o h d) :
    ¬test «rav-zera» «rav-chisda» o False d ∧ ¬test «rav-zera» «rav-chisda» o h False ↔ h ∧ d := by
  simp [test,«rav-zera»,«rav-chisda»] at * <;> grind

end Talmud.ScrollSilenceScope
