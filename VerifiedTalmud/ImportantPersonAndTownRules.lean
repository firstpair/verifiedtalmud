import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9a:3–4. Rav Yeimar bar Shelemya objects to Rava, who does not answer. Rav Pappa limits the right to a place without an important person. The flag marks collectors who are trusted, as the verse says of those who paid the workmen. -/
namespace Talmud.ImportantPersonAndTownRules
open Catalog

def paragraph3 : List String := ["איתיביה", "רב", "יימר", "בר", "שלמיא", "לרבא", "ולהסיע", "על", "קיצתם", "לא", "אהדר", "ליה", "רבא", "אמר", "רב", "פפא", "שפיר", "עבד", "דלא", "אהדר", "ליה", "מידי", "ה\"מ", "היכא", "דליכא", "אדם", "חשוב", "אבל", "היכא", "דאיכא", "אדם", "חשוב", "לאו", "כל", "כמינייהו", "דמתנו"]
def paragraph4 : List String := ["תנו", "רבנן", "אין", "מחשבין", "בצדקה", "עם", "גבאי", "צדקה", "ולא", "בהקדש", "עם", "הגזברין", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(מלכים", "ב", "יב,", "טז)", "ולא", "יחשבו", "את", "האנשים", "אשר", "יתנו", "את", "הכסף", "על", "ידם", "לתת", "לעושי", "המלאכה", "כי", "באמונה", "הם", "עושים"]

def words : List String := paragraph3 ++ paragraph4
abbrev binding (importantPerson hisConsent : Bool) := !importantPerson || hisConsent
abbrev audited (trusted : Bool) := !trusted

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 2).take 3 = ["יימר", "בר", "שלמיא"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["לרבא", "ולהסיע"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 28).take 8 = ["היכא", "דאיכא", "אדם", "חשוב", "לאו", "כל", "כמינייהו", "דמתנו"]) ∧
    (binding true c = c ∧ binding false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yeimar-b-shelemya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 38).take 6 = ["אין", "מחשבין", "בצדקה", "עם", "גבאי", "צדקה"]) ∧
    (audited t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ImportantPersonAndTownRules
