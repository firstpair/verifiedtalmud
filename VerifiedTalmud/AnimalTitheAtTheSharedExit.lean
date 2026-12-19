import VerifiedTalmud.Catalog
/-! 50a:9–12. In Rabba’s simultaneous-exit case, model the uncertainty by two possible orderings of whole animals. The ranks always differ by one and sum to twenty-one, with exactly one animal in tenth place. Use only the narrower question of receiving some sanctity in the specified mistaken sequence. For positions other than the tenth, calling the animal tenth counts here only at a neighboring position. The sacrificial statuses need not be equal. -/
namespace Talmud.AnimalTitheAtTheSharedExit
open Catalog

def paragraph9 : List String := ["והרי", "מעשר", "בהמה", "דליתיה", "לחצאין"]
def paragraph10 : List String := ["ואמר", "(רבה)", "יצאו", "שנים", "בעשירי", "וקראן", "עשירי", "עשירי", "ואחד", "עשר", "מעורבין", "זה", "בזה"]
def paragraph11 : List String := ["שאני", "מעשר", "בהמה", "דאיתיה", "בזה", "אחר", "זה", "בטעות"]
def paragraph12 : List String := ["דתנן", "קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "שלשתן", "מקודשין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context50ap10 : List String := ["ואמר", "(רבה)", "יצאו", "שנים", "בעשירי", "וקראן", "עשירי", "עשירי", "ואחד", "עשר", "מעורבין", "זה", "בזה"]
def context50ap8 : List String := ["שאני", "מעשר", "דאיתיה", "לחצאין", "דאי", "אמר", "תקדוש", "פלגא", "פלגא", "דחיטתא", "קדשה"]
def candidates (reverseOrder : Bool) := if reverseOrder then (11,10) else (10,11)
def receives (position called : Nat) :=
  decide (position = 10 ∨ (called = 10 ∧ (position = 9 ∨ position = 11)))
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context50ap10.drop 1).take 1 = ["(רבה)"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 4 = ["מעשר", "בהמה", "דליתיה", "לחצאין"] ∧
     (words.drop 7).take 3 = ["יצאו", "שנים", "בעשירי"] ∧
     (words.drop 12).take 6 = ["עשירי", "ואחד", "עשר", "מעורבין", "זה", "בזה"]) ∧
    (((context50ap8.drop 6).take 5 = ["תקדוש", "פלגא", "פלגא", "דחיטתא", "קדשה"]) ∧ ((candidates r).1 + (candidates r).2 = 21 ∧ ((candidates r).1 + 1 = (candidates r).2 ∨ (candidates r).2 + 1 = (candidates r).1) ∧ ((candidates r).1 = 10 ↔ (candidates r).2 = 11))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    ((words.drop 22).take 4 = ["בזה", "אחר", "זה", "בטעות"] ∧
     (words.drop 27).take 3 = ["קרא", "לתשיעי", "עשירי"] ∧
     (words.drop 35).take 2 = ["שלשתן", "מקודשין"]) ∧
    (receives 10 9 = true ∧ (receives n 10 = true ↔ 9 ≤ n ∧ n ≤ 11)) := by
  refine ⟨by decide, ?_⟩
  simp [receives] <;> omega

end Talmud.AnimalTitheAtTheSharedExit
