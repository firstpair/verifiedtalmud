import VerifiedTalmud.Catalog
/-! 14b:9–11. The owner pours oil on it and puts frankincense on it, before it is brought to the sons of Aaron. The priest brings it near the altar; four steps in all. -/
namespace Talmud.TheMealOfferingBroughtToAaronsSons
open Catalog

def paragraph9 : List String := ["ונותן", "עליה", "שמנה", "ולבונתה", "שנאמר", "(ויקרא", "ב,", "א)", "ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה"]
def paragraph10 : List String := ["ומוליכה", "אצל", "כהן", "דכתיב", "(ויקרא", "ב,", "ב)", "והביאה", "אל", "בני", "אהרן", "וגו'"]
def paragraph11 : List String := ["וכהן", "מוליכה", "אצל", "מזבח", "דכתיב", "(ויקרא", "ב,", "ח)", "והגישה", "אצל", "המזבח"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev steps : List String := ["oil", "frankincense", "to the priest", "to the altar"]

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 22).take 3 = ["אל", "בני", "אהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 8).take 6 = ["ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה"]) ∧
    (steps.take 2 = ["oil", "frankincense"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 34).take 3 = ["והגישה", "אצל", "המזבח"]) ∧
    (steps.getLast? = some "to the altar" ∧ steps.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMealOfferingBroughtToAaronsSons
