import VerifiedTalmud.Catalog
/-! 23b:14. The sun is said to see neither concave side. The repeated construction introduces the moon and the bow. This is the exposition of Job. The moon comes first again, with concern for distress. The bow follows with a concern about what worshippers of the sun might say. -/
namespace Talmud.PeaceAboveInYohanansReadingOfJob
open Catalog

def words : List String := ["דא\"ר", "יוחנן", "מאי", "דכתיב", "(איוב", "כה,", "ב)", "המשל", "ופחד", "עמו", "עושה", "שלום", "במרומיו", "מעולם", "לא", "ראתה", "חמה", "פגימתה", "של", "לבנה", "ולא", "פגימתה", "של", "קשת", "פגימתה", "של", "לבנה", "דחלשה", "דעתה", "פגימתה", "של", "קשת", "דלא", "לימרו", "עובדי", "החמה"]

abbrev skies119 := words.drop 17

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «book-of-job» then decide ((words.drop 4).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 0).take 7 = ["דא\"ר", "יוחנן", "מאי", "דכתיב", "(איוב", "כה,", "ב)"] ∧
     (words.drop 13).take 11 = ["מעולם", "לא", "ראתה", "חמה", "פגימתה", "של", "לבנה", "ולא", "פגימתה", "של", "קשת"]) ∧
    (skies119.take 2 = (skies119.drop 4).take 2 ∧ skies119[2]? = some "לבנה" ∧ skies119[6]? = some "קשת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 24).take 5 = ["פגימתה", "של", "לבנה", "דחלשה", "דעתה"] ∧
     (words.drop 29).take 7 = ["פגימתה", "של", "קשת", "דלא", "לימרו", "עובדי", "החמה"]) ∧
    (skies119.take 3 = (skies119.drop 7).take 3 ∧ (skies119.drop 4).take 3 = (skies119.drop 12).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeaceAboveInYohanansReadingOfJob
