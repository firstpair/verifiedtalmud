import VerifiedTalmud.Catalog
/-! 41a:4–6, 41a:7–9, 41a:10. Against Rav Huna son of Rav Natan’s proposed firstborn reading, the reply distinguishes later consecration of ordinary stock from offspring sacred at birth. The two textual routes can have different scope. Use the parallel list, including an animal worshipped and one of mixed stock. A text covering only ordinary stock cannot, by that fact alone, supply the exclusion for consecrated offspring. Give each route its own warrant, without using a rule about opening the womb for the separate classification of firstborns. -/
namespace Talmud.TwoRoutesToConsecration
open Catalog

def paragraph4 : List String := ["אלא", "מאי", "דקדשים", "מאמו", "אמו", "נפקא"]
def paragraph5 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "דקדשים", "היינו", "דאצריכי", "תרי", "קראי", "חד", "לבהמת", "חולין", "דאוליד", "דרך", "דופן", "ואקדשה"]
def paragraph6 : List String := ["וחד", "לבהמת", "קדשים", "דאוליד", "דרך", "דופן", "וקסבר", "ולדות", "קדשים", "בהוייתן", "הן", "קדושים", "אלא", "אי", "אמרת", "דבכור", "מפטר", "רחם", "נפקא"]
def paragraph7 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והכלאים"]
def paragraph8 : List String := ["הני", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "הרובע", "והנרבע", "מן", "הבקר", "להוציא", "את", "הנעבד", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח"]
def paragraph9 : List String := ["ותו", "כלאים", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "או", "עז", "שור", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה"]
def paragraph10 : List String := ["אלא", "אצטריכו", "תרי", "קראי", "חד", "לבהמת", "חולין", "וחד", "לבהמת", "קדשים", "הכא", "נמי", "איצטריך", "תרי", "קראי"]
def context41ap2 : List String := ["קתני", "מיהת", "יוצא", "דופן", "דלא", "מאי", "לאו", "יוצא", "דופן", "דקדשים", "אמר", "רב", "הונא", "בריה", "דרב", "נתן", "לא", "יוצא", "דופן", "דבכור"]
def context41ap3 : List String := ["בכור", "מפטר", "רחם", "נפקא"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def excluded (consecratedAtBirth ordinaryText sacredText : Bool) :=
  if consecratedAtBirth then sacredText else ordinaryText
def complete (ordinaryText sacredText : Bool) :=
  excluded true ordinaryText sacredText && excluded false ordinaryText sacredText

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((context41ap2.drop 11).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  false

theorem routes (b : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (context41ap3.drop 0).take 4 = ["בכור", "מפטר", "רחם", "נפקא"] ∧
     (words.drop 2).take 4 = ["דקדשים", "מאמו", "אמו", "נפקא"] ∧
     (words.drop 17).take 6 = ["לבהמת", "חולין", "דאוליד", "דרך", "דופן", "ואקדשה"] ∧
     (words.drop 30).take 5 = ["ולדות", "קדשים", "בהוייתן", "הן", "קדושים"]) ∧
    (excluded b true false ≠ excluded b true true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem comparison (s : Bool) :
    ((words.drop 45).take 6 = ["מדקתני", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והכלאים"] ∧
     (words.drop 64).take 5 = ["מן", "הבקר", "להוציא", "את", "הנעבד"] ∧
     (words.drop 93).take 3 = ["שור", "פרט", "לכלאים"]) ∧
    (complete true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem necessity (o s : Bool) :
    ((words.drop 104).take 6 = ["חד", "לבהמת", "חולין", "וחד", "לבהמת", "קדשים"]) ∧
    (complete o s = false ↔ o = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.TwoRoutesToConsecration
