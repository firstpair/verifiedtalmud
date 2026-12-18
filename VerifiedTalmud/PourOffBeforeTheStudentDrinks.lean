import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 27b:14–16. The flags mark that some water was poured off first and that the rest is given to a student. Rav’s son is Ḥiyya and Rav Huna’s son is Rabba, both named in the first paragraph. A person may not give his student the rest of his water unless he poured some off; the story of the fastidious student who refused and died illustrates it. Drinking oneself is not restricted. -/
namespace Talmud.PourOffBeforeTheStudentDrinks
open Catalog

def paragraph14 : List String := ["א\"ל", "רב", "לחייא", "בריה", "וכן", "א\"ל", "רב", "הונא", "לרבה", "בריה", "חשיך", "תקין", "נפשך", "וקדים", "תקין", "נפשך", "כי", "היכי", "דלא", "תרחק", "תוב", "וגלי", "כסי", "וקום"]
def paragraph15 : List String := ["שטוף", "ושתי", "[שטוף]", "ואחית", "וכשאתה", "שותה", "מים", "שפוך", "מהן", "ואח\"כ", "תן", "לתלמידך"]
def paragraph16 : List String := ["כדתניא", "לא", "ישתה", "אדם", "מים", "ויתן", "לתלמידו", "אלא", "אם", "כן", "שפך", "מהן", "ומעשה", "באחד", "ששתה", "מים", "ולא", "שפך", "מהן", "ונתן", "לתלמידו", "ואותו", "תלמיד", "איסטניס", "היה", "ולא", "רצה", "לשתות", "ומת", "בצמא", "באותה", "שעה", "אמרו", "לא", "ישתה", "אדם", "מים", "ויתן", "לתלמידו", "אא\"כ", "שפך", "מהן", "רב", "אשי", "אמר", "הילכך", "האי", "תלמידא", "דשפיך", "קמי", "רביה", "לית", "ביה", "משום", "אפקירותא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayPass (pouredFirst toStudent : Bool) := !toStudent || pouredFirst

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["א\"ל", "רב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 2).take 2 = ["לחייא", "בריה"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 8).take 2 = ["לרבה", "בריה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((paragraph16.drop 42).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-ashi» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 31).take 2 = ["שפוך", "מהן"]) ∧
    (mayPass false true = false ∧ mayPass true s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (participant «rav-ashi» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 43).take 5 = ["אלא", "אם", "כן", "שפך", "מהן"]) ∧
    (mayPass p false = true ∧ mayPass false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PourOffBeforeTheStudentDrinks
