import VerifiedTalmud.Catalog
/-! 5a:10–13. For the cases cited by Rav Yosef record prior fitness and current liability to launder. Compare later disqualification with a defect from inception. Assume an otherwise qualifying blood stain. Do not decide disputed mixed cases of collection and sprinkling. -/
namespace Talmud.FitnessHistoryAndLaundering
open Catalog

def paragraph10 : List String := ["מתקיף", "לה", "רב", "יוסף", "ואי", "ס\"ד", "איכא", "לפלוגי", "הכי", "הא", "דתנן", "התם"]
def paragraph11 : List String := ["חטאת", "פסולה", "אין", "דמה", "טעון", "כיבוס", "בין", "שהיתה", "לה", "שעת", "הכושר", "ונפסלה", "ובין", "שלא", "היתה", "לה", "שעת", "הכושר", "ונפסלה"]
def paragraph12 : List String := ["אי", "זו", "היא", "שהיתה", "לה", "שעת", "הכושר", "ונפסלה", "שלנה", "ושנטמאת", "או", "שיצאה"]
def paragraph13 : List String := ["איזוהי", "שלא", "היתה", "לה", "שעת", "הכושר", "שנשחטה", "חוץ", "למקומה", "חוץ", "לזמנה", "ושקבלו", "פסולין", "וזרקו", "את", "דמה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev fitnessHistory (defectiveStart laterLoss : Bool) := (!defectiveStart,!defectiveStart && !laterLoss)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רב", "יוסף"] ∧
     (words.drop 12).take 6 = ["חטאת", "פסולה", "אין", "דמה", "טעון", "כיבוס"] ∧
     (words.drop 39).take 4 = ["שלנה", "ושנטמאת", "או", "שיצאה"] ∧
     (words.drop 54).take 5 = ["ושקבלו", "פסולין", "וזרקו", "את", "דמה"]) ∧
    (fitnessHistory false true = (true,false) ∧ fitnessHistory true false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 13 = ["בין", "שהיתה", "לה", "שעת", "הכושר", "ונפסלה", "ובין", "שלא", "היתה", "לה", "שעת", "הכושר", "ונפסלה"]) ∧
    ((fitnessHistory a b).2 = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FitnessHistoryAndLaundering
