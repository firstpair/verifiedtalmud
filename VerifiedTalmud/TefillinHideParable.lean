import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108a:11–12. The first flag marks a pure species, the second proper slaughter. The baraita allows hides of pure animals that died otherwise. He allows the hide of a pure animal that was not slaughtered but keeps the prohibition on eating it. -/
namespace Talmud.TefillinHideParable
open Catalog

def paragraph11 : List String := ["ת\"ר", "כותבין", "תפילין", "על", "גבי", "עור", "בהמה", "טהורה", "ועל", "גבי", "עור", "חיה", "טהורה", "ועל", "גבי", "עור", "נבלות", "וטרפות", "שלהן", "ונכרכות", "בשערן", "ונתפרות", "בגידן", "והלכה", "למשה", "מסיני", "שהתפילין", "נכרכות", "בשערן", "ונתפרות", "בגידן", "אבל", "אין", "כותבין", "לא", "על", "גבי", "עור", "בהמה", "טמאה", "ולא", "על", "גבי", "עור", "חיה", "טמאה", "ואינו", "צריך", "לומר", "על", "גבי", "עור", "נבלה", "וטרפה", "שלהן", "ואין", "נכרכין", "בשערן", "ואין", "נתפרות", "בגידן"]
def paragraph12 : List String := ["וזו", "שאילה", "שאל", "ביתוסי", "אחד", "את", "ר'", "יהושע", "הגרסי", "מניין", "שאין", "כותבין", "תפילין", "על", "עור", "בהמה", "טמאה", "דכתיב", "(שמות", "יג,", "ט)", "למען", "תהיה", "תורת", "ה'", "בפיך", "מדבר", "המותר", "בפיך", "אלא", "מעתה", "על", "גבי", "עור", "נבלות", "וטרפות", "אל", "יכתבו", "א\"ל", "אמשול", "לך", "משל", "למה\"ד", "לשני", "בני", "אדם", "שנתחייבו", "הריגה", "למלכות", "אחד", "הרגו", "מלך", "ואחד", "הרגו", "איספקליטור)", "איזה", "מהן", "משובח", "הוי", "אומר", "זה", "שהרגו", "מלך", "אלא", "מעתה", "יאכלו", "אמר", "ליה", "התורה", "אמרה", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "ואת", "אמרת", "יאכלו", "א\"ל", "קאלוס:"]

def words : List String := paragraph11 ++ paragraph12
abbrev fitForWriting (pureSpecies _slaughtered : Bool) := pureSpecies
abbrev mayEat (pureSpecies slaughtered : Bool) := pureSpecies && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-hagarsi» then decide ((words.drop 68).take 2 = ["יהושע", "הגרסי"]) else
  false

theorem textualCase (p a b : Bool) :
    (inPassage «rabbi-yehoshua-hagarsi» = true ∧
     (words.drop 1).take 7 = ["כותבין", "תפילין", "על", "גבי", "עור", "בהמה", "טהורה"] ∧
     (words.drop 13).take 6 = ["ועל", "גבי", "עור", "נבלות", "וטרפות", "שלהן"]) ∧
    (fitForWriting p a = fitForWriting p b) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases b <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-yehoshua-hagarsi» = true ∧
     (words.drop 129).take 2 = ["התורה", "אמרה"] ∧
     (words.drop 134).take 7 = ["לא", "תאכלו", "כל", "נבלה", "ואת", "אמרת", "יאכלו"]) ∧
    (fitForWriting p s ≠ mayEat p s ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TefillinHideParable
