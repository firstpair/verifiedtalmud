import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:3:5. Rav Huna and Hiyya son of Rav transmit two possible title rules after the disputed sale.
MODEL: No speaker assignment. The switch selects the document-sensitive view. The other view awards Levi title regardless. Reuben and Levi are hypothetical parties.
-/
namespace Talmud.ForeclosureTitleAlternatives
open Catalog

def test (v w : Person) (s d l : Prop) := v=«rav-huna» ∧ w=«rav-hiyya-b-rav» ∧ ((l ↔ ¬(s ∧ d)))

theorem criterion (d l : Prop) :
    test «rav-huna» «rav-hiyya-b-rav» True d l ∧ test «rav-huna» «rav-hiyya-b-rav» False d l ↔ ¬d ∧ l := by
  simp [test,«rav-huna»,«rav-hiyya-b-rav»] at * <;> grind

theorem boundary (s d : Prop) (q : test «rav-huna» «rav-hiyya-b-rav» s d False) :
    test «rav-huna» «rav-hiyya-b-rav» (¬s) d True ∧ test «rav-huna» «rav-hiyya-b-rav» s (¬d) True := by
  simp [test,«rav-huna»,«rav-hiyya-b-rav»] at * <;> grind

end Talmud.ForeclosureTitleAlternatives
