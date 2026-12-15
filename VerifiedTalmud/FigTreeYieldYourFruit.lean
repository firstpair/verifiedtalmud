import VerifiedTalmud.Catalog
/-! 24a:2–3. A man who had no mercy on his own son and daughter would have none on a student. The flags mark mercy on his children and being a student. He said “fig tree, fig tree, yield your fruit” and it did, though it was not its time. The flags mark the son’s plea and the season. -/
namespace Talmud.FigTreeYieldYourFruit
open Catalog

def paragraph2 : List String := ["א\"ל", "ולאו", "קמיה", "דר'", "יוסי", "דמן", "יוקרת", "הוה", "שכיח", "מר", "א\"ל", "(הין)", "א\"ל", "ומ\"ט", "שבקיה", "מר", "ואתא", "הכא", "אמר", "ליה", "גברא", "דעל", "בריה", "ועל", "ברתיה", "לא", "חס", "עלי", "דידי", "היכי", "חייס"]
def paragraph3 : List String := ["בריה", "מאי", "היא", "יומא", "חד", "הוו", "אגרי", "ליה", "אגירי", "בדברא", "נגה", "להו", "ולא", "אייתי", "להו", "ריפתא", "אמרו", "ליה", "לבריה", "כפינן", "הוו", "יתבי", "תותי", "תאינתא", "אמר", "תאנה", "תאנה", "הוציאי", "פירותיך", "ויאכלו", "פועלי", "אבא", "אפיקו", "ואכלו"]

def words : List String := paragraph2 ++ paragraph3
abbrev expectsPity (pitiesChildren isStudent : Bool) : Bool := pitiesChildren
abbrev figYields (sonPrayed inSeason : Bool) : Bool := sonPrayed || inSeason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-from-yokrat» then decide ((words.drop 4).take 3 = ["יוסי", "דמן", "יוקרת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-from-yokrat» = true ∧
     (words.drop 20).take 11 = ["גברא", "דעל", "בריה", "ועל", "ברתיה", "לא", "חס", "עלי", "דידי", "היכי", "חייס"]) ∧
    (expectsPity false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-from-yokrat» = true ∧
     (words.drop 56).take 4 = ["תאנה", "תאנה", "הוציאי", "פירותיך"]) ∧
    (figYields true s = true ∧ figYields false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FigTreeYieldYourFruit
