import VerifiedTalmud.Catalog
/-! 62b:13–15. Track support for both conclusions. The father supplies the receipt precedent and the delivery question needs separate evidence. Count Mari’s women and Ashi’s woman bringing her own document as independent evidence for delivery. -/
namespace Talmud.ReceiptAndDeliveryEvidence
open Catalog

def paragraph13 : List String := ["תא", "שמע", "לפיכך", "אם", "אמר", "לו", "הבעל", "אי", "איפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "אם", "רצה", "לחזור", "יחזור", "והא", "הכא", "דחד", "שליח", "הוא", "וש\"מ", "כשר", "לקבלה", "כשר", "להולכה"]
def paragraph14 : List String := ["פשוט", "מינה", "איש", "הוי", "שליח", "לקבלה", "שכן", "אב", "מקבל", "גט", "לבתו", "קטנה", "אשה", "להולכה", "תיבעי", "לך", "מאי", "אמר", "רב", "מרי", "ת\"ש", "אף", "הנשים", "שאין", "נאמנות", "לומר", "מת", "בעלה", "נאמנות", "להביא", "את", "גיטה", "והתם", "הולכה", "היא"]
def paragraph15 : List String := ["אמר", "רב", "אשי", "מסיפא", "נמי", "שמע", "מינה", "דקתני", "סיפא", "האשה", "עצמה", "מביאה", "את", "גיטה", "ובלבד", "שהיא", "צריכה", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "ואוקימנא", "בהולכה", "ש\"מ:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev supported (father women self : Bool) := father && (women || self)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 47).take 2 = ["רב", "מרי"]) else
  if p = «rav-ashi» then decide ((words.drop 65).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 12 = ["פשוט", "מינה", "איש", "הוי", "שליח", "לקבלה", "שכן", "אב", "מקבל", "גט", "לבתו", "קטנה"] ∧
     (words.drop 41).take 4 = ["אשה", "להולכה", "תיבעי", "לך"]) ∧
    (supported f false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 46).take 4 = ["אמר", "רב", "מרי", "ת\"ש"] ∧
     (words.drop 57).take 4 = ["נאמנות", "להביא", "את", "גיטה"] ∧
     (words.drop 64).take 7 = ["אמר", "רב", "אשי", "מסיפא", "נמי", "שמע", "מינה"] ∧
     (words.drop 86).take 3 = ["ואוקימנא", "בהולכה", "ש\"מ:"]) ∧
    (supported true w s = false ↔ w = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.ReceiptAndDeliveryEvidence
