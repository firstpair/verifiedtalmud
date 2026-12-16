import VerifiedTalmud.Catalog
/-! 76b:1–2. For the reversed case compare receipt by the agent with delivery to the woman. Assume the agent has received the document. The actual response accepts only a receiving role. Gate the timing test by that acceptance before attempting to infer reliance. -/
namespace Talmud.TheReversedInstructionsAndTheAgentsRefusal
open Catalog

def paragraph1 : List String := ["הכי", "השתא", "בשלמא", "אי", "איתמר", "איפכא", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "הבא", "לי", "גיטי", "והוא", "אומר", "הילך", "כמו", "שאמרה", "ואמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "משיגיע", "גט", "לידו", "מגורשת", "אלמא", "דאדיבורא", "דידה", "קא", "סמיך"]
def paragraph2 : List String := ["אי", "נמי", "משהגיע", "גט", "לידה", "מגורשת", "אלמא", "דאדיבורא", "דידיה", "קא", "סמיך", "אלא", "התם", "משום", "דעקר", "שליח", "לשליחותי'", "לגמרי", "דא\"ל", "שליח", "לקבלה", "הוינא", "להולכה", "לא", "הוינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev effective107 (receiptRole agentHas wifeHas : Bool) := if receiptRole then agentHas else wifeHas

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 1 = ["ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 22).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 3 = ["אי", "איתמר", "איפכא"] ∧
     (words.drop 27).take 4 = ["משיגיע", "גט", "לידו", "מגורשת"] ∧
     (words.drop 36).take 6 = ["אי", "נמי", "משהגיע", "גט", "לידה", "מגורשת"]) ∧
    (effective107 true true w ≠ effective107 false true w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 5 = ["משום", "דעקר", "שליח", "לשליחותי'", "לגמרי"] ∧
     (words.drop 55).take 6 = ["שליח", "לקבלה", "הוינא", "להולכה", "לא", "הוינא"]) ∧
    ((r && effective107 r true w) = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.TheReversedInstructionsAndTheAgentsRefusal
