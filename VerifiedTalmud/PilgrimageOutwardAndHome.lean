import VerifiedTalmud.Catalog
/-! 8b:6–9. Compare the scope of Elazar’s teaching with the outward inference alone in Issi’s exposition. Separate the pilgrimage duty for an otherwise eligible person from the teaching about journeys. -/
namespace Talmud.PilgrimageOutwardAndHome
open Catalog

def paragraph6 : List String := ["איתמר", "א\"ר", "אלעזר", "שלוחי", "מצוה", "אינן", "ניזוקין", "לא", "בהליכתן", "ולא", "בחזירתן", "כמאן"]
def paragraph7 : List String := ["כי", "האי", "תנא", "דתניא", "איסי", "בן", "יהודה", "אומר", "כלפי", "שאמרה", "תורה", "(שמות", "לד,", "כד)", "ולא", "יחמוד", "איש", "את", "ארצך", "מלמד", "שתהא", "פרתך", "רועה", "באפר", "ואין", "חיה", "מזיקתה", "תרנגולתך", "מנקרת", "באשפה", "ואין", "חולדה", "מזיקתה"]
def paragraph8 : List String := ["והלא", "דברים", "ק\"ו", "ומה", "אלו", "שדרכן", "לזוק", "אינן", "ניזוקין", "בני", "אדם", "שאין", "דרכן", "לזוק", "על", "אחת", "כמה", "וכמה", "אין", "לי", "אלא", "בהליכה", "בחזרה", "מנין", "תלמוד", "לומר", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך", "מלמד", "שתלך", "ותמצא", "אהלך", "בשלום"]
def paragraph9 : List String := ["וכי", "מאחר", "דאפילו", "בחזירה", "בהליכה", "למה", "לי", "לכדר'", "אמי", "דא\"ר", "אמי", "כל", "אדם", "שיש", "לו", "קרקע", "עולה", "לרגל", "ושאין", "לו", "קרקע", "אין", "עולה", "לרגל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev covered (returning outward home : Bool) := if returning then home else outward
abbrev obligated (land eligible : Bool) := land && eligible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «issi-b-yehudah» then decide ((words.drop 16).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 91).take 1 = ["אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 8 = ["שלוחי", "מצוה", "אינן", "ניזוקין", "לא", "בהליכתן", "ולא", "בחזירתן"] ∧
     (words.drop 67).take 2 = ["בחזרה", "מנין"]) ∧
    (covered r true true ≠ covered r true false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 94).take 13 = ["כל", "אדם", "שיש", "לו", "קרקע", "עולה", "לרגל", "ושאין", "לו", "קרקע", "אין", "עולה", "לרגל"]) ∧
    (obligated l true = l ∧ covered r true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.PilgrimageOutwardAndHome
