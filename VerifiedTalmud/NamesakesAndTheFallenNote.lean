import VerifiedTalmud.Catalog
/-! 172b:6–8. The first flag marks Abaye’s view, the second that the note could only have fallen from a namesake in the same town. On the view that answers Abaye, there is no concern for a fallen note at all. Abaye is not concerned that a note fell from one particular namesake, but he is concerned that it fell from someone among the public. -/
namespace Talmud.NamesakesAndTheFallenNote
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "לנפילה", "לא", "חיישינן", "ומנא", "תימרא", "דלא", "חיישינן", "לנפילה"]
def paragraph7 : List String := ["דתנן", "שנים", "שהיו", "בעיר", "אחת", "שם", "אחד", "יוסף", "בן", "שמעון", "ושם", "אחר", "יוסף", "בן", "שמעון", "אינן", "יכולין", "להוציא", "שטר", "חוב", "זה", "על", "זה", "ולא", "אחר", "יכול", "להוציא", "עליהן", "שטר", "חוב", "הא", "הם", "על", "אחרים", "יכולין", "ואמאי", "ליחוש", "לנפילה", "אלא", "לאו", "שמע", "מינה", "לנפילה", "לא", "חיישינן"]
def paragraph8 : List String := ["ואביי", "לנפילה", "דחד", "לא", "חיישינן", "לנפילה", "דרבים", "חיישינן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev fearFallenNote (abayeView fromNamesake : Bool) : Bool := abayeView && !fromNamesake

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 55).take 1 = ["ואביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["לנפילה", "לא", "חיישינן", "ומנא", "תימרא"]) ∧
    (fearFallenNote false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 56).take 7 = ["לנפילה", "דחד", "לא", "חיישינן", "לנפילה", "דרבים", "חיישינן"]) ∧
    (fearFallenNote true true = false ∧ fearFallenNote true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamesakesAndTheFallenNote
