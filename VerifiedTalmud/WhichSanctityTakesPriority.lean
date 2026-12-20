import VerifiedTalmud.Catalog
/-! 47a:8, 47a:9. Rabbi Eliezer protects the nazirite who owes an offering. The Sages protect the priest with permanent sanctity. Priority here means remaining pure when the other can take care of the unattended dead. Both priests have enduring status. Replace the first criterion with the distinctive bull offering named in the continuation. Only selection by that criterion separates the two. -/
namespace Talmud.WhichSanctityTakesPriority
open Catalog

def paragraph8 : List String := ["גמ׳", "בשלמא", "כהן", "גדול", "ונזיר", "האי", "סבר", "כהן", "גדול", "עדיף", "והאי", "סבר", "נזיר", "עדיף"]
def paragraph9 : List String := ["משוח", "בשמן", "המשחה"]
def context47ap6 : List String := ["מתני׳", "כהן", "גדול", "ונזיר", "אין", "מיטמאין", "לקרוביהן", "אבל", "מיטמאין", "למת", "מצוה", "היו", "מהלכין", "בדרך", "ומצאו", "מת", "מצוה", "רבי", "אליעזר", "אומר", "יטמא", "כהן", "גדול", "ואל", "יטמא", "נזיר", "וחכמים", "אומרים", "יטמא", "נזיר", "ואל", "יטמא", "כהן", "הדיוט"]
def context47ap7 : List String := ["אמר", "להם", "רבי", "אליעזר", "יטמא", "כהן", "שאינו", "מביא", "קרבן", "על", "טומאתו", "ואל", "יטמא", "נזיר", "שהוא", "מביא", "קרבן", "על", "טומאתו", "אמרו", "לו", "יטמא", "נזיר", "שאין", "קדושתו", "קדושת", "עולם", "ואל", "יטמא", "כהן", "שקדושתו", "קדושת", "עולם:"]
def context47bp1 : List String := ["ומרובה", "בגדים", "משוח", "בשמן", "המשחה", "עדיף", "דאילו", "משוח", "בשמן", "המשחה", "מביא", "פר", "הבא", "על", "כל", "המצות", "ואילו", "מרובה", "בגדים", "אין", "מביא"]
def words : List String := paragraph8 ++ paragraph9

def priority (useOffering owesOffering permanent : Bool) :=
  if useOffering then owesOffering else permanent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context47ap6.drop 17).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem comparison (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context47ap7.drop 13).take 6 = ["נזיר", "שהוא", "מביא", "קרבן", "על", "טומאתו"] ∧
     (context47ap7.drop 29).take 4 = ["כהן", "שקדושתו", "קדושת", "עולם:"] ∧
     (words.drop 5).take 9 = ["האי", "סבר", "כהן", "גדול", "עדיף", "והאי", "סבר", "נזיר", "עדיף"]) ∧
    (priority p true false = p ∧ priority p false true = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem twoPriests (useBull : Bool) :
    ((context47bp1.drop 6).take 10 = ["דאילו", "משוח", "בשמן", "המשחה", "מביא", "פר", "הבא", "על", "כל", "המצות"] ∧
     (words.drop 14).take 3 = ["משוח", "בשמן", "המשחה"]) ∧
    (priority useBull true true ≠ priority useBull false true ↔ useBull = true) := by
  refine ⟨by decide, ?_⟩
  cases useBull <;> decide

end Talmud.WhichSanctityTakesPriority
