import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 3a:14. Rav Natan bar Manyumi transmits the distinction between no water and complete emptiness.
MODEL: Compare the narrow clause with an absolute reading excluding both snakes and scorpions. The narrow clause alone does not prove the positive narrative details.
-/
namespace Talmud.EmptyPitReading
open Catalog

def test (v : Person) (r a s c : Prop) := v=«rabbi-natan-b-manyumi» ∧ (¬a ∧ (r → ¬s ∧ ¬c))

def attribution14 : List String := ["אמר", "רב", "כהנא", "דרש", "רב", "נתן", "בר", "מניומי", "משום", "ר'", "תנחום", "מאי", "דכתיב", "(בראשית", "לז,", "כד)", "והבור", "רק", "אין", "בו", "מים", "משמע", "שנאמר", "והבור", "רק", "איני", "יודע", "שאין", "בו", "מים", "אלא", "מים", "אין", "בו", "אבל", "נחשים", "ועקרבים", "יש", "בו"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution14.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rabbi-tanchum» then decide ((attribution14.drop 9).take 2 = ["ר'", "תנחום"]) else
  false

theorem criterion (a s c : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-tanchum» = true) ∧
    (test «rabbi-natan-b-manyumi» False a s c ∧ ¬test «rabbi-natan-b-manyumi» True a s c ↔ ¬a ∧ (s ∨ c)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-tanchum» = true) ∧
    (test «rabbi-natan-b-manyumi» False a True c ∧ test «rabbi-natan-b-manyumi» False a False c ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EmptyPitReading
