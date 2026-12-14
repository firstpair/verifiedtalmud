import VerifiedTalmud.Catalog
/-! 34a:3–5. The flag marks a deliberate violation. The exposition is given as the reason of Rabbi Yoḥanan HaSandlar. A true flag assigns the biblical view to a disputant. The paragraph does not say who held which view. -/
namespace Talmud.ShabbatLaborProduct
open Catalog

def paragraph3 : List String := ["מאי", "טעמא", "דרבי", "יוחנן", "הסנדלר", "כדדריש", "ר'", "חייא", "אפיתחא", "דבי", "נשיאה", "(שמות", "לא,", "יד)", "ושמרתם", "את", "השבת", "כי", "קדש", "היא", "לכם", "מה", "קודש", "אסור", "באכילה", "אף", "מעשה", "שבת", "אסורין", "באכילה", "אי", "מה", "קודש", "אסור", "בהנאה", "אף", "מעשה", "שבת", "אסור", "בהנאה", "ת\"ל", "לכם", "שלכם", "יהא"]
def paragraph4 : List String := ["יכול", "אפילו", "בשוגג", "ת\"ל", "מחלליה", "מות", "יומת", "במזיד", "אמרתי", "לך", "ולא", "בשוגג"]
def paragraph5 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מעשה", "שבת", "דאורייתא", "וחד", "אמר", "דרבנן", "מאן", "דאמר", "דאורייתא", "כדאמרן", "מאן", "דאמר", "דרבנן", "אמר", "קרא", "קדש", "היא", "היא", "קודש", "ואין", "מעשיה", "קודש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev forbiddenToEat (deliberate : Bool) := deliberate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 3).take 2 = ["יוחנן", "הסנדלר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 7).take 1 = ["חייא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 21).take 9 = ["מה", "קודש", "אסור", "באכילה", "אף", "מעשה", "שבת", "אסורין", "באכילה"] ∧
     (words.drop 51).take 5 = ["במזיד", "אמרתי", "לך", "ולא", "בשוגג"]) ∧
    (forbiddenToEat d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 61).take 8 = ["חד", "אמר", "מעשה", "שבת", "דאורייתא", "וחד", "אמר", "דרבנן"] ∧
     (words.drop 80).take 5 = ["היא", "קודש", "ואין", "מעשיה", "קודש"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShabbatLaborProduct
