import VerifiedTalmud.Catalog
/-! 73b:9–11. Rav Yitzhak bar Yosef reports Rabbi Yohanan at 73b:5. Count at least two referents. The flags denote flesh from the body, flesh from the limb, and the whole limb. Hold ordinary flesh in the list. Compare the rejected exemption for separated flesh from the limb with the requirement of susceptibility. -/
namespace Talmud.TwoReferentsForThePlural
open Catalog

def paragraph9 : List String := ["אי", "מההיא", "ה\"א", "מאי", "הוכשרו", "אבשר"]
def paragraph10 : List String := ["והא", "הוכשרו", "קתני", "מהו", "דתימא", "חד", "לבשר", "הפורש", "מן", "הבהמה", "וחד", "לבשר", "הפורש", "מן", "האבר"]
def paragraph11 : List String := ["ומאי", "אולמיה", "דהאי", "מהאי", "סלקא", "דעתך", "אמינא", "הואיל", "ומטמא", "טומאה", "חמורה", "אגב", "אביו", "אימא", "לא", "ליבעי", "הכשר", "קמשמע", "לן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def context73bp5 : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "הכל", "מודים", "שמיתה", "עושה", "ניפול", "ואין", "שחיטה", "עושה", "ניפול"]
abbrev plural1999 (body limb whole : Bool) := (body && limb) || (body && whole) || (limb && whole)
def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((context73bp5.drop 1).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context73bp5.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b l : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["מאי", "הוכשרו", "אבשר"] ∧
     (words.drop 11).take 10 = ["חד", "לבשר", "הפורש", "מן", "הבהמה", "וחד", "לבשר", "הפורש", "מן", "האבר"]) ∧
    (plural1999 b l false = true ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 12 = ["הואיל", "ומטמא", "טומאה", "חמורה", "אגב", "אביו", "אימא", "לא", "ליבעי", "הכשר", "קמשמע", "לן"]) ∧
    (plural1999 true false w ≠ plural1999 true true w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoReferentsForThePlural
