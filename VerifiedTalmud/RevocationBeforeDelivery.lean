import VerifiedTalmud.Catalog
/-! 59a:14–15. Rabbi Yoḥanan’s objection allows personal notification and sending another messenger. In both cases assume effective notice before delivery and a revocable instruction. Contrast a verbal mandate with an act. Before receipt by the intended recipient, the cancellation test separates these classifications. -/
namespace Talmud.RevocationBeforeDelivery
open Catalog

def paragraph14 : List String := ["איתיביה", "השולח", "גט", "לאשתו", "והגיע", "בשליח", "או", "ששלח", "אחריו", "שליח", "ואמר", "לו", "גט", "שנתתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל", "והא", "נתינת", "גט", "ליד", "שליח", "דכי", "נתינת", "מעות", "ליד", "אשה", "דמי", "וקתני", "הרי", "זה", "בטל"]
def paragraph15 : List String := ["התם", "נמי", "כל", "כמה", "דלא", "מטא", "גיטא", "לידה", "דיבור", "ודיבור", "הוא", "אתי", "דיבור", "ומבטל", "דיבור"]

def words : List String := paragraph14 ++ paragraph15
def context59ap13 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "ביטל", "אם", "עד", "שלא", "תרם", "ביטל", "אין", "תרומתו", "תרומה", "והא", "הכא", "דדיבור", "ודיבור", "הוא", "וקאתי", "דיבור", "ומבטל", "דיבור", "שאני", "נתינת", "מעות", "ליד", "אשה", "דכי", "מעשה", "דמו", "ולא", "אתי", "דיבור", "ומבטל", "מעשה"]
def speechCanCancel (recipientReceived treatedAsAct : Bool) : Bool :=
  !recipientReceived && !treatedAsAct
def mandateRevoked (personal messenger delivered : Bool) :=
  (personal || messenger) && speechCanCancel delivered false
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context59ap13.drop 1).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context59ap13.drop 3).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (direct other : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 4 = ["או", "ששלח", "אחריו", "שליח"] ∧
     (words.drop 12).take 8 = ["גט", "שנתתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל"]) ∧
    (mandateRevoked direct other false = true ↔ direct = true ∨ other = true) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> cases other <;> decide

theorem consequence (delivered act : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 6 = ["כל", "כמה", "דלא", "מטא", "גיטא", "לידה"] ∧
     (words.drop 46).take 4 = ["אתי", "דיבור", "ומבטל", "דיבור"]) ∧
    (speechCanCancel delivered act = true ↔ delivered = false ∧ act = false) := by
  refine ⟨by decide, ?_⟩
  cases delivered <;> cases act <;> decide

end Talmud.RevocationBeforeDelivery
