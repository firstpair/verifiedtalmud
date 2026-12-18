import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27b:11-12. Rav Hisda’s response distinguishes initial silence under intimidation from false testimony.
MODEL: Test the stated presumption that a witness will not both withhold the truth and lie. Keep nonappearance for another reason distinct.
-/
namespace Talmud.WitnessSilenceAsymmetry
open Catalog

def test (v : Person) (f l s : Prop) := v=«rav-chisda» ∧ (¬(f ∧ l) ∧ (f → s))

def attribution11 : List String := ["כי", "הא", "דמרי", "בר", "איסק", "ואמרי", "לה", "חנא", "בר", "איסק", "אתא", "ליה", "אחא", "מבי", "חוזאה", "א\"ל", "פלוג", "לי", "בנכסי", "דאבא", "א\"ל", "לא", "ידענא", "לך", "אתא", "לקמיה", "דרב", "חסדא", "א\"ל", "שפיר", "קאמר", "לך", "דכתיב", "(בראשית", "מב,", "ח)", "ויכר", "יוסף", "את", "אחיו", "והם", "לא", "הכירהו", "מלמד", "שיצא", "בלא", "חתימת", "זקן", "ובא", "בחתימת", "זקן"]

def participant (p : Person) : Bool :=
  if p = «mari-b-isak» then decide ((attribution11.drop 2).take 3 = ["דמרי", "בר", "איסק"]) else
  if p = «hana-b-isak» then decide ((attribution11.drop 7).take 3 = ["חנא", "בר", "איסק"]) else
  if p = «joseph» then decide ((attribution11.drop 37).take 1 = ["יוסף"]) else
  false

theorem criterion (f l s : Prop) (h : test «rav-chisda» f l s) (q : f) :
    (participant «mari-b-isak» = true ∧
     participant «hana-b-isak» = true ∧
     participant «joseph» = true) ∧
    (s ∧ ¬l ∧ ¬test «rav-chisda» f True s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l s : Prop) :
    (participant «mari-b-isak» = true ∧
     participant «hana-b-isak» = true ∧
     participant «joseph» = true) ∧
    (test «rav-chisda» False l s ∧ ¬test «rav-chisda» True l s ↔ l ∨ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.WitnessSilenceAsymmetry
