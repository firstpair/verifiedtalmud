import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:9:19. Rabbi Zeira asks which passages count as headings in the qualification on hearing and answering.
MODEL: Read the qualification as requiring answers at headings but not throughout. Compare the unqualified hearing test. Leave the order of the Rav and Abba bar Hana transmission unresolved.
-/
namespace Talmud.HearingAndHeadings
open Catalog

def test (v : Person) (h a : Prop) := v=«rav-zera» ∧ (h ∧ a)

theorem criterion (h a : Prop) :
    (h ∧ ¬test «rav-zera» h a) ↔ h ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (h a b : Prop) (q : test «rav-zera» h (a ∨ b)) :
    (test «rav-zera» h a ∧ test «rav-zera» h b ↔ a ∧ b) ∧ (¬test «rav-zera» h a → test «rav-zera» h b) := by
  simp [test] at * <;> grind

end Talmud.HearingAndHeadings
