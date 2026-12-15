import VerifiedTalmud.Catalog
/-! 64a:5–6. The first flag says she is betrothed, the second that she comes with a claim that she wants children. A widow awaiting her yavam gets no such letter. Only when she claims she wants a staff for her hand and a spade for her burial, children to support and bury her; without that claim there is no letter. -/
namespace Talmud.RebelLetterForTheBetrothed
open Catalog

def paragraph5 : List String := ["במאי", "אוקימתא", "להא", "דשמואל", "בשתבעה", "היא", "האי", "כותבין", "אגרת", "מרד", "על", "ארוסה", "לארוסה", "מיבעי", "ליה", "הא", "לא", "קשיא", "תני", "לארוסה"]
def paragraph6 : List String := ["מאי", "שנא", "שומרת", "יבם", "דלא", "דאמרינן", "לה", "זיל", "לא", "מפקדת", "ארוסה", "נמי", "נימא", "לה", "זיל", "לא", "מפקדת", "אלא", "בבאה", "מחמת", "טענה", "דאמרה", "בעינא", "חוטרא", "לידא", "ומרה", "לקבורה"]

def words : List String := paragraph5 ++ paragraph6
abbrev rebelLetter (betrothed claim : Bool) : Bool := betrothed && claim

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["דשמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["כותבין", "אגרת", "מרד", "על", "ארוסה"]) ∧
    (rebelLetter false c = false ∧ rebelLetter true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 5 = ["בעינא", "חוטרא", "לידא", "ומרה", "לקבורה"]) ∧
    (rebelLetter true false = false ∧ rebelLetter true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebelLetterForTheBetrothed
