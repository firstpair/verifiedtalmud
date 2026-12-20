import VerifiedTalmud.Catalog
import VerifiedTalmud.LearnedCourtsAndUnavailableWitnesses
/-! 5a:1, 5a:5, 5a:6–7. Use the eligibility categories of this mishna. A later loss of capacity leaves a possible route by verification. Ineligibility at delivery forecloses it. This isolates the timing behind the comparison of Rava and Rabba. In the stated agency arrangement keep the challenge risk fixed. The rule covers every agency case meeting that condition. Frequency is not an additional test within this class. The answer removes the anticipated challenge when the husband himself brings the document. Even imposing the agency test would not restore a requirement once its stated rationale is absent. -/
namespace Talmud.AgentStatusAtDeliveryAndAtDeclaration
open Catalog

def paragraph1 : List String := ["אילימא", "חרש", "חרש", "בר", "איתויי", "גיטא", "הוא", "והתנן", "הכל", "כשרים", "להביא", "את", "הגט", "חוץ", "מחרש", "שוטה", "וקטן"]
def paragraph5 : List String := ["והא", "אשה", "דלא", "שכיחא", "ותנן", "האשה", "עצמה", "מביאה", "גיטה", "ובלבד", "שצריכה", "לומר", "בפ\"נ", "ובפ\"נ", "שלא", "תחלוק", "בשליחות"]
def paragraph6 : List String := ["אי", "הכי", "בעל", "נמי", "אלמה", "תניא", "הוא", "עצמו", "שהביא", "גיטו", "אין", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם"]
def paragraph7 : List String := ["טעמא", "מאי", "אמור", "רבנן", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "דילמא", "אתי", "בעל", "מערער", "ופסיל", "ליה", "השתא", "מינקט", "נקיט", "ליה", "בידיה", "וערעורי", "קא", "מערער", "עליה"]
def context5ap2 : List String := ["ואמר", "רב", "יוסף", "הכא", "במאי", "עסקינן", "כגון", "שנתנו", "לה", "כשהוא", "פקח", "ולא", "הספיק", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "עד", "שנתחרש", "לרבא", "ניחא", "לרבה", "קשיא"]
def context4bp18 : List String := ["תנן", "המביא", "גט", "ממדינת", "הים", "ואינו", "יכול", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "אם", "יש", "עליו", "עדים", "יתקיים", "בחותמיו", "והוינן", "בה", "מאי", "ואינו", "יכול", "לומר"]
def context5ap4 : List String := ["אי", "הכי", "אינו", "יכול", "נמי", "פקח", "ונתחרש", "מילתא", "דלא", "שכיחא", "ומילתא", "דלא", "שכיחא", "לא", "גזור", "בה", "רבנן"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7

def residual (eligible speech verified : Bool) :=
  eligible && LearnedCourtsAndUnavailableWitnesses.fallback speech verified
def required (agency challenge : Bool) := agency && challenge

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context5ap2.drop 0).take 3 = ["ואמר", "רב", "יוסף"]) else
  if p = «rava» then decide ((context5ap2.drop 20).take 2 = ["לרבא", "ניחא"]) else
  if p = «rabbah-b-nachmani» then decide ((context5ap2.drop 22).take 2 = ["לרבה", "קשיא"]) else
  false

theorem timing (v : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context4bp18.drop 5).take 7 = ["ואינו", "יכול", "לומר", "בפני", "נכתב", "ובפני", "נחתם"] ∧
     (words.drop 0).take 7 = ["אילימא", "חרש", "חרש", "בר", "איתויי", "גיטא", "הוא"] ∧
     (words.drop 13).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (residual false false v = false ∧ (residual true false v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem uniform (agency : Bool) :
    ((context5ap4.drop 7).take 3 = ["מילתא", "דלא", "שכיחא"] ∧
     (words.drop 22).take 4 = ["האשה", "עצמה", "מביאה", "גיטה"] ∧
     (words.drop 31).take 3 = ["שלא", "תחלוק", "בשליחות"]) ∧
    (required agency true = agency ∧ required true true = true) := by
  refine ⟨by decide, ?_⟩
  cases agency <;> decide

theorem husband (a : Bool) :
    ((words.drop 40).take 7 = ["הוא", "עצמו", "שהביא", "גיטו", "אין", "צריך", "לומר"] ∧
     (words.drop 61).take 6 = ["דילמא", "אתי", "בעל", "מערער", "ופסיל", "ליה"] ∧
     (words.drop 68).take 4 = ["מינקט", "נקיט", "ליה", "בידיה"]) ∧
    (required a false = false ∧ (required a false ≠ required a true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AgentStatusAtDeliveryAndAtDeclaration
