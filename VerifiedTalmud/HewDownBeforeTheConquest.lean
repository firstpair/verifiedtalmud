import VerifiedTalmud.Catalog
/-! 45b:10–12. Hewing down idols outside the land comes before conquest, conquest before eradication in it; the second flag marks conquest first. Pursue first and burn afterwards; the first flag marks the step done first. -/
namespace Talmud.HewDownBeforeTheConquest
open Catalog

def paragraph10 : List String := ["ורבנן", "האי", "ואשריהם", "תגדעון", "מאי", "עבדי", "ליה", "לכדר'", "יהושע", "בן", "לוי", "דא\"ר", "יהושע", "בן", "לוי", "גידועי", "עבודת", "כוכבים", "קודמין", "לכיבוש", "ארץ", "ישראל", "כיבוש", "ארץ", "ישראל", "קודם", "לביעור", "עבודת", "כוכבים"]
def paragraph11 : List String := ["דתני", "רב", "יוסף", "(דברים", "יב,", "ג)", "ונתצתם", "את", "מזבחותם", "והנח", "ושברתם", "את", "מצבותם", "והנח"]
def paragraph12 : List String := ["והנח", "ס\"ד", "שריפה", "בעי", "אמר", "רב", "הונא", "רדוף", "ואח\"כ", "שרוף"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev order (hewFirst conquerFirst : Bool) := hewFirst && !conquerFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 4 = ["יהושע", "בן", "לוי", "גידועי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 3 = ["דתני", "רב", "יוסף"]) else
  if p = «rav-huna» then decide ((words.drop 48).take 3 = ["רב", "הונא", "רדוף"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 7 = ["כיבוש", "ארץ", "ישראל", "קודם", "לביעור", "עבודת", "כוכבים"]) ∧
    (order h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 50).take 3 = ["רדוף", "ואח\"כ", "שרוף"]) ∧
    (order true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HewDownBeforeTheConquest
