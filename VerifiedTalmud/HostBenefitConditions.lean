import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:25. Rabbi Yose bar Hanina reports the comparison of hospitality toward a scholar with daily offerings.
MODEL: Test the stated sufficient ground only. For two occasions model hosting and providing benefit as paired conditions on the same occasion, without a converse about all merit.
-/
namespace Talmud.HostBenefitConditions
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-yose-b-chanina» ∧ (a ∧ b ∨ c ∧ d)

def attribution25 : List String := ["עובר", "עלינו", "תמיד", "א\"ר", "יוסי", "בר'", "חנינא", "משום", "רבי", "אליעזר", "בן", "יעקב", "כל", "המארח", "תלמיד", "חכם", "בתוך", "ביתו", "ומהנהו", "מנכסיו", "מעלה", "עליו", "הכתוב", "כאילו", "מקריב", "תמידין."]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-berakhot» then decide ((attribution25.drop 8).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem criterion (a b c d : Prop) :
    (participant «eliezer-ben-yaakov-berakhot» = true) ∧
    ((a ∨ c) ∧ (b ∨ d) ∧ ¬test «rabbi-yose-b-chanina» a b c d ↔ a ∧ ¬b ∧ ¬c ∧ d ∨ ¬a ∧ b ∧ c ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) :
    (participant «eliezer-ben-yaakov-berakhot» = true) ∧
    (test «rabbi-yose-b-chanina» a b c True ∧ ¬test «rabbi-yose-b-chanina» a b c False ↔ c ∧ ¬(a ∧ b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HostBenefitConditions
