import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 41b:5–7. The first flag marks an interrogation question and the second a witness who says he does not know. Rami bar Ḥama puts the difficulty to Rav Kahana and Rav Safra. Testimony stands only if it can still be shown to be conspiratory. An unanswered interrogation removes the time and place, so it cannot be refuted; an unanswered examination does not. -/
namespace Talmud.InterrogationOrExamination
open Catalog

def paragraph5 : List String := ["רב", "כהנא", "ורב", "ספרא", "תנו", "סנהדרין", "בי", "רבה", "פגע", "בהו", "רמי", "בר", "חמא", "אמר", "להו", "מאי", "אמריתו", "בה", "בסנהדרין", "דבי", "רבה", "אמרי", "ליה", "ומאי", "אמרינן", "בה", "בסנהדרין", "גרידתא", "ומאי", "קשיא", "לך"]
def paragraph6 : List String := ["א\"ל", "מהא", "דקתני", "מה", "בין", "חקירות", "לבדיקות", "חקירות", "אחד", "אומר", "איני", "יודע", "עדותן", "בטילה", "בדיקות", "אמר", "אחד", "איני", "יודע", "ואפי'", "שנים", "אומרים", "אין", "אנו", "יודעים", "עדותן", "קיימת", "מכדי", "אידי", "ואידי", "דאורייתא", "היא", "מאי", "שנא", "חקירות", "ומאי", "שנא", "בדיקות"]
def paragraph7 : List String := ["א\"ל", "הכי", "השתא", "בחקירות", "אמר", "אחד", "איני", "יודע", "עדותן", "בטילה", "דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה", "בדיקות", "אמר", "אחד", "מהן", "איני", "יודע", "עדותן", "קיימת", "עדות", "שאתה", "יכול", "להזימה", "הוא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev refutable (interrogation unknown : Bool) := !(interrogation && unknown)
abbrev stands (interrogation unknown : Bool) := refutable interrogation unknown

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["ורב", "ספרא"]) else
  if p = «rami-b-hama» then decide ((words.drop 10).take 3 = ["רמי", "בר", "חמא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph5.drop 0).take 2 = ["רב", "כהנא"]) else
  if p = «rabbah-b-nachmani» then decide ((paragraph5.drop 6).take 2 = ["בי", "רבה"]) else
  false

theorem textualCase (i u : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 38).take 7 = ["חקירות", "אחד", "אומר", "איני", "יודע", "עדותן", "בטילה"] ∧
     (words.drop 63).take 6 = ["מאי", "שנא", "חקירות", "ומאי", "שנא", "בדיקות"]) ∧
    (stands i u = false ↔ i = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases u <;> decide

theorem consequence (u : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    ((inPassage «rav-safra» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 79).take 7 = ["דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה"] ∧
     (words.drop 94).take 5 = ["עדות", "שאתה", "יכול", "להזימה", "הוא"]) ∧
    (refutable false u = true ∧ (refutable true u = true ↔ u = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.InterrogationOrExamination
