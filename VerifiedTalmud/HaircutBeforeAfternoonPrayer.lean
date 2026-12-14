import VerifiedTalmud.Catalog
/-! 9b:3–5. The flags mark that the time has arrived and that he has already prayed. The flags mark the time near the great afternoon prayer and an elaborate undertaking such as Ben Elasa’s haircut. Rav Aḥa bar Ya’akov offers another reading. -/
namespace Talmud.HaircutBeforeAfternoonPrayer
open Catalog

def paragraph3 : List String := ["אם", "התחילו", "אין", "מפסיקין", "נימא", "תיהוי", "תיובתא", "דר'", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "בן", "לוי", "כיון", "שהגיע", "זמן", "תפלת", "המנחה", "אסור", "לאדם", "שיטעום", "כלום", "קודם", "שיתפלל", "תפלת", "המנחה"]
def paragraph4 : List String := ["לא", "לעולם", "סמוך", "למנחה", "גדולה", "ובתספורת", "בן", "אלעשה", "ולא", "למרחץ", "לכולא", "מילתא", "דמרחץ", "ולא", "לבורסקי", "לבורסקי", "גדולה", "ולא", "לאכול", "בסעודה", "גדולה", "ולא", "לדין", "בתחלת", "דין"]
def paragraph5 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "לעולם", "בתספורת", "דידן", "לכתחלה", "אמאי", "לא", "ישב", "גזירה", "שמא", "ישבר", "הזוג", "ולא", "למרחץ", "להזיע", "בעלמא", "לכתחלה", "אמאי", "לא", "גזירה", "שמא", "יתעלפה", "ולא", "לבורסקי", "לעיוני", "בעלמא", "לכתחלה", "אמאי", "לא", "דילמא", "חזי", "פסידא", "בזביניה", "ומטריד", "ולא", "לאכול", "בסעודה", "קטנה", "לכתחלה", "אמאי", "לא", "דילמא", "אתי", "לאמשוכי", "ולא", "לדין", "בגמר", "הדין", "לכתחלה", "אמאי", "לא", "דילמא", "חזי", "טעמא", "וסתר", "דינא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayTaste (minhaTimeArrived prayed : Bool) : Bool := !minhaTimeArrived || prayed
abbrev mayStart (nearGreatMinha elaborate : Bool) : Bool := !(nearGreatMinha && elaborate)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 1 = ["לוי"]) else
  if p = «ben-elasa» then decide ((words.drop 36).take 1 = ["אלעשה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 55).take 1 = ["אחא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «ben-elasa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 16).take 9 = ["כיון", "שהגיע", "זמן", "תפלת", "המנחה", "אסור", "לאדם", "שיטעום", "כלום"]) ∧
    (mayTaste true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «ben-elasa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 34).take 3 = ["ובתספורת", "בן", "אלעשה"]) ∧
    (mayStart true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HaircutBeforeAfternoonPrayer
