import VerifiedTalmud.Catalog
/-! 62b:6–12. The husband alone can appoint for delivery. Given the wife’s prior appointment, distinguish acceptance, an explicit refusal, “here you are” and the disputed wording. Only the last tests the inference about acquisition before arrival. Use the uncontested male delivery and female receipt examples. A model with interchangeable roles and a model without them both explain two separate agents. -/
namespace Talmud.ReceiptDeliveryAndTwoAgents
open Catalog

def paragraph6 : List String := ["דס\"ד", "אמינא", "הואיל", "ובעל", "לאו", "בר", "שויה", "שליח", "לקבלה", "הוא", "אע\"ג", "דמטא", "גיטא", "לידה", "לא", "להוי", "גיטא", "קמ\"ל", "דהתקבל", "והולך", "קאמר"]
def paragraph7 : List String := ["תנן", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור", "מאי", "לאו", "לא", "שנא", "אקבלה", "לא", "שנא", "אהולכה"]
def paragraph8 : List String := ["לא", "אקבלה"]
def paragraph9 : List String := ["ת\"ש", "לפיכך", "אם", "אמר", "לו", "הבעל", "אי", "איפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "אם", "רצה", "לחזור", "יחזור", "טעמא", "דאמר", "אי", "איפשי", "הא", "לא", "אמר", "אי", "איפשי", "אם", "רצה", "לחזור", "לא", "יחזור", "ש\"מ", "הולך", "כזכי", "דמי"]
def paragraph10 : List String := ["דילמא", "בהילך"]
def paragraph11 : List String := ["פשיטא", "איש", "הוי", "שליח", "להולכה", "שכן", "בעל", "מוליך", "גט", "לאשתו", "ואשה", "הויא", "שליח", "לקבלה", "שכן", "אשה", "מקבלת", "גיטה", "מיד", "בעלה", "איש", "לקבלה", "והאשה", "להולכה", "מאי"]
def paragraph12 : List String := ["ת\"ש", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט", "זה", "לאשתי", "אם", "רצה", "לחזור", "יחזור", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור", "מאי", "לאו", "בחד", "שליח", "וש\"מ", "כשר", "לקבלה", "כשר", "להולכה", "לא", "בשני", "שלוחין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Instruction where
  | receive | deliver | here | refuseReceipt
  deriving DecidableEq
def finalBeforeArrival (wifeAppointed deliverAcquires : Bool) (i : Instruction) :=
  wifeAppointed && (i == .receive || i == .here || (deliverAcquires && i == .deliver))
def eligible (crossRoles man delivery : Bool) := crossRoles || man == delivery

theorem textualCase (i : Instruction) :
    ((words.drop 18).take 3 = ["דהתקבל", "והולך", "קאמר"] ∧
     (words.drop 24).take 8 = ["התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור"] ∧
     (words.drop 40).take 2 = ["לא", "אקבלה"] ∧
     (words.drop 48).take 4 = ["אי", "איפשי", "שתקבל", "לה"] ∧
     (words.drop 74).take 4 = ["ש\"מ", "הולך", "כזכי", "דמי"] ∧
     (words.drop 78).take 2 = ["דילמא", "בהילך"]) ∧
    ((finalBeforeArrival true true i ≠ finalBeforeArrival true false i ↔ i = .deliver) ∧ finalBeforeArrival false true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (cross man : Bool) :
    ((words.drop 81).take 4 = ["איש", "הוי", "שליח", "להולכה"] ∧
     (words.drop 90).take 4 = ["ואשה", "הויא", "שליח", "לקבלה"] ∧
     (words.drop 100).take 5 = ["איש", "לקבלה", "והאשה", "להולכה", "מאי"] ∧
     (words.drop 130).take 4 = ["מאי", "לאו", "בחד", "שליח"] ∧
     (words.drop 139).take 3 = ["לא", "בשני", "שלוחין"]) ∧
    ((eligible cross true true = true ∧ eligible cross false false = true) ∧ ((eligible cross man true = true ∧ eligible cross man false = true) ↔ cross = true)) := by
  refine ⟨by decide, ?_⟩
  cases cross <;> cases man <;> decide

end Talmud.ReceiptDeliveryAndTwoAgents
