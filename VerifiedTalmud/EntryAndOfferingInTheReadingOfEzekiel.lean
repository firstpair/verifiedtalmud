import VerifiedTalmud.Catalog
/-! 16a:1–2. Keep the two interpreters in sequence and distinguish the book citation. Compare fitness to enter and fitness to offer in the case discussed. -/
namespace Talmud.EntryAndOfferingInTheReadingOfEzekiel
open Catalog

def paragraph1 : List String := ["זו", "עשירית", "האיפה", "שלו", "דברי", "רבי", "יהודה"]
def paragraph2 : List String := ["ר\"ש", "אומר", "(יחזקאל", "מד,", "כז)", "בבאו", "יקריב", "בזמן", "שראוי", "לביאה", "ראוי", "להקרבה", "בזמן", "שאינו", "ראוי", "לביאה", "אינו", "ראוי", "להקרבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev interpreters := [«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]
abbrev sourceBook := «ezekiel»
abbrev agrees (entry offering : Bool) := (entry = true → offering = true) ∧ (entry = false → offering = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 1 = ["ר\"ש"]) else
  if p = «ezekiel» then decide ((words.drop 9).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 7 = ["זו", "עשירית", "האיפה", "שלו", "דברי", "רבי", "יהודה"] ∧
     (words.drop 7).take 7 = ["ר\"ש", "אומר", "(יחזקאל", "מד,", "כז)", "בבאו", "יקריב"]) ∧
    (interpreters.head? = some «rabbi-yehudah-b-ilai» ∧ interpreters.getLast? = some «shimon-bar-yochai» ∧ «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» ∧ sourceBook = «ezekiel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 14).take 12 = ["בזמן", "שראוי", "לביאה", "ראוי", "להקרבה", "בזמן", "שאינו", "ראוי", "לביאה", "אינו", "ראוי", "להקרבה"]) ∧
    (agrees e o ↔ e = o) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

end Talmud.EntryAndOfferingInTheReadingOfEzekiel
