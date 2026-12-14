import VerifiedTalmud.Catalog
/-! 41b:26–27. The first flag marks the need to relieve oneself and the second that leaving is otherwise prohibited. Rabba rules that human dignity overrides the prohibition. The first flag marks a clever person and the second that he went out for his needs. If he is clever he goes back into his original boundary, and once in, he is in. -/
namespace Talmud.HumanDignityAndTheBoundary
open Catalog

def paragraph26 : List String := ["בעו", "מיניה", "מרבה", "הוצרך", "לנקביו", "מהו", "אמר", "להם", "גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]
def paragraph27 : List String := ["אמרי", "נהרדעי", "אי", "פיקח", "הוא", "עייל", "לתחומא", "וכיון", "דעל", "על"]

def words : List String := paragraph26 ++ paragraph27
abbrev mayGoOut (needsRelief prohibited : Bool) := needsRelief || !prohibited
abbrev reenters (clever wentOutForNeed : Bool) := clever && wentOutForNeed

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["מרבה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 8 = ["גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]) ∧
    (mayGoOut true p = true ∧ mayGoOut false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 5 = ["אי", "פיקח", "הוא", "עייל", "לתחומא"]) ∧
    (reenters c true = c ∧ reenters c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HumanDignityAndTheBoundary
