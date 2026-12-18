import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 97b:3. The scroll account sent to Rav Yosef states seven thousand years and Rav Aha son of Rava transmits five thousand.
MODEL: Compare the two lower bounds after the same origin. Treat n as whole years elapsed from the reported 4291 mark and count a threshold as reached at completion of the stated number of years. This is textual arithmetic and not a prediction.
-/
namespace Talmud.RenewalThresholdVersions
open Catalog

def test (v : Person) (n : Nat) := v=«rav-yosef-b-chiyya» ∧ 7000≤4291+n ∨ v=«rav-aha-b-rava» ∧ 5000≤4291+n

def attribution3 : List String := ["שלח", "ליה", "רב", "חנן", "בר", "תחליפא", "לרב", "יוסף", "מצאתי", "אדם", "אחד", "ובידו", "מגילה", "אחת", "כתובה", "אשורית", "ולשון", "קדש", "אמרתי", "לו", "זו", "מניין", "לך", "אמר", "לי", "לחיילות", "של", "רומי", "נשכרתי", "ובין", "גינזי", "רומי", "מצאתיה", "וכתוב", "בה", "לאחר", "ד'", "אלפים", "ומאתים", "ותשעים", "ואחד", "שנה", "לבריאתו", "של", "עולם", "העולם", "יתום", "מהן", "מלחמות", "תנינים", "מהן", "מלחמות", "גוג", "ומגוג", "ושאר", "ימות", "המשיח", "ואין", "הקב\"ה", "מחדש", "את", "עולמו", "אלא", "לאחר", "שבעת", "אלפים", "שנה", "רב", "אחא", "בריה", "דרבא", "אמר", "לאחר", "חמשת", "אלפים", "שנה", "איתמר"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-tahlifa» then decide ((attribution3.drop 2).take 4 = ["רב", "חנן", "בר", "תחליפא"]) else
  if p = «gog-of-magog» then decide ((attribution3.drop 52).take 1 = ["גוג"]) else
  if p = «magog» then decide ((attribution3.drop 53).take 1 = ["ומגוג"]) else
  false

theorem criterion (n : Nat) :
    (participant «rav-hanan-b-tahlifa» = true ∧
     participant «gog-of-magog» = true ∧
     participant «magog» = true) ∧
    (test «rav-aha-b-rava» n ∧ ¬test «rav-yosef-b-chiyya» n ↔ 709≤n ∧ n<2709) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rav-aha-b-rava»] at * <;> grind

theorem boundary (n : Nat) :
    (participant «rav-hanan-b-tahlifa» = true ∧
     participant «gog-of-magog» = true ∧
     participant «magog» = true) ∧
    (test «rav-yosef-b-chiyya» (n+2000) ↔ test «rav-aha-b-rava» n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rav-aha-b-rava»] at * <;> grind

end Talmud.RenewalThresholdVersions
