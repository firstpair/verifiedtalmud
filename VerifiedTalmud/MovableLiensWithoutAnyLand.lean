import VerifiedTalmud.Catalog
/-! 44b:4–7. Assume land and Hisda’s wording requirements. Test both possible treatments of a prior clause covering later acquisitions. Restrict the model to a lien on movables through land. The witnesses exclude ownership of land at any time. -/
namespace Talmud.MovableLiensWithoutAnyLand
open Catalog

def paragraph4 : List String := ["וליחוש", "דלמא", "אקני", "ליה", "מטלטלי", "אגב", "מקרקעי", "דאמר", "רבה", "אי", "אקני", "ליה", "מטלטלי", "אגב", "מקרקעי", "קני", "מקרקעי", "קני", "מטלטלי", "ואמר", "רב", "חסדא", "והוא", "דכתב", "ליה", "דלא", "כאסמכתא", "ודלא", "כטופסא", "דשטרי"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שלקח", "ומכר", "לאלתר"]
def paragraph6 : List String := ["וליחוש", "דילמא", "דאיקני", "הוא", "שמעת", "מינה", "דאיקני", "קנה", "ומכר", "קנה", "והוריש", "לא", "משתעבד"]
def paragraph7 : List String := ["לא", "צריכא", "דקאמרי", "עדים", "ידעינן", "ביה", "בהאי", "דלא", "הוה", "ליה", "ארעא", "מעולם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev lien (land wording immediate future : Bool) := land && wording && (!immediate || future)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["רבה"]) else
  if p = «rav-chisda» then decide ((words.drop 20).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 7).take 8 = ["דאמר", "רבה", "אי", "אקני", "ליה", "מטלטלי", "אגב", "מקרקעי"] ∧
     (words.drop 19).take 11 = ["ואמר", "רב", "חסדא", "והוא", "דכתב", "ליה", "דלא", "כאסמכתא", "ודלא", "כטופסא", "דשטרי"] ∧
     (words.drop 33).take 4 = ["כגון", "שלקח", "ומכר", "לאלתר"]) ∧
    (lien true true true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w i f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 37).take 4 = ["וליחוש", "דילמא", "דאיקני", "הוא"] ∧
     (words.drop 52).take 10 = ["דקאמרי", "עדים", "ידעינן", "ביה", "בהאי", "דלא", "הוה", "ליה", "ארעא", "מעולם"]) ∧
    (lien false w i f = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> cases f <;> decide

end Talmud.MovableLiensWithoutAnyLand
