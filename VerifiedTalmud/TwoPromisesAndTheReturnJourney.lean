import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 142a:3–5. Treat either named commandment as carrying the promise and fix the reported death on return. Model Rabbi Ya’akov’s distinction between an immediate guarantee and a promise concerning the world to come. The latter outcome is unobserved. -/
namespace Talmud.TwoPromisesAndTheReturnJourney
open Catalog

def paragraph3 : List String := ["גמ׳", "תניא", "דבי", "ר'", "יעקב", "אומר", "אין", "לך", "כל", "מצוה", "ומצוה", "שבתורה", "שמתן", "שכרה", "בצדה", "שאין", "תחיית", "המתים", "תלויה", "בה", "בכבוד", "אב", "ואם", "כתיב", "(דברים", "ה,", "טו)", "למען", "יאריכון", "ימיך", "ולמען", "ייטב", "לך", "בשילוח", "הקן", "כתיב", "למען", "ייטב", "לך", "והארכת", "ימים"]
def paragraph4 : List String := ["הרי", "שאמר", "לו", "אביו", "עלה", "לבירה", "והבא", "לי", "גוזלות", "ועלה", "ושלח", "את", "האם", "ולקח", "את", "הבנים", "ובחזרתו", "נפל", "ומת", "היכן", "אריכות", "ימיו", "של", "זה", "והיכן", "טובתו", "של", "זה", "אלא", "למען", "יאריכון", "ימיך", "בעולם", "שכולו", "ארוך", "ולמען", "ייטב", "לך", "לעולם", "שכולו", "טוב"]
def paragraph5 : List String := ["ודלמא", "לא", "הוה", "הכי", "ר'", "יעקב", "מעשה", "חזא", "ודלמא", "מהרהר", "בעבירה", "הוה", "מחשבה", "רעה", "אין", "הקב\"ה", "מצרפה", "למעשה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev promised (honor release : Bool) := honor || release
abbrev challenge (immediate honor release survived : Bool) := immediate && promised honor release && !survived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-grandson-of-aher» then decide ((words.drop 4).take 1 = ["יעקב"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbi-yaakov-grandson-of-aher» = true ∧
     (words.drop 20).take 4 = ["בכבוד", "אב", "ואם", "כתיב"] ∧
     (words.drop 33).take 3 = ["בשילוח", "הקן", "כתיב"] ∧
     (words.drop 51).take 9 = ["ושלח", "את", "האם", "ולקח", "את", "הבנים", "ובחזרתו", "נפל", "ומת"]) ∧
    (challenge true h r false = false ↔ h = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yaakov-grandson-of-aher» = true ∧
     (words.drop 60).take 9 = ["היכן", "אריכות", "ימיו", "של", "זה", "והיכן", "טובתו", "של", "זה"] ∧
     (words.drop 73).take 3 = ["בעולם", "שכולו", "ארוך"] ∧
     (words.drop 79).take 3 = ["לעולם", "שכולו", "טוב"]) ∧
    (challenge i true true false = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoPromisesAndTheReturnJourney
