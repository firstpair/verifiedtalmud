import VerifiedTalmud.Catalog
/-! 63a:1–2. The first flag marks the bill reaching the agent’s hand, the second that the husband said “here it is, as she said”. Once the bill reaches his hand she is divorced, given that the husband gave it on her terms. The first flag marks the agent uprooting his agency entirely, the second the bill reaching him. Here the agent said he is an agent to receive and not to deliver, so his receipt does not divorce her. -/
namespace Talmud.AgentToReceiveOrToDeliver
open Catalog

def paragraph1 : List String := ["בשלמא", "אי", "איתמר", "איפכא", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "הבא", "לי", "גיטי", "והוא", "אמר", "הילך", "כמה", "שאמרה", "וא\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "כיון", "שהגיע", "גט", "לידו", "מגורשת", "אלמא", "אדיבורא", "דידה", "הוא", "דקא", "סמיך"]
def paragraph2 : List String := ["א\"נ", "לידה", "אדיבורא", "דידיה", "קא", "סמיך", "אלא", "הכא", "משום", "דעקריה", "שליח", "לשליחותיה", "לגמרי", "הוא", "דאמר", "שליח", "לקבלה", "הוינא", "להולכה", "לא", "הוינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev divorced (reachedHim saidAsSheSaid : Bool) : Bool := reachedHim && saidAsSheSaid
abbrev divorcedOnReceipt (uprootedAgency reached : Bool) : Bool := reached && !uprootedAgency

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["אמר", "רב", "כיון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["כיון", "שהגיע", "גט", "לידו", "מגורשת"]) ∧
    (divorced true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 6 = ["שליח", "לקבלה", "הוינא", "להולכה", "לא", "הוינא"]) ∧
    (divorcedOnReceipt true r = false ∧ divorcedOnReceipt false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AgentToReceiveOrToDeliver
