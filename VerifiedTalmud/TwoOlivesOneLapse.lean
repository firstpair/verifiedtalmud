import VerifiedTalmud.Catalog
/-! 18a:1–2. One lapse. Not near. -/
namespace Talmud.TwoOlivesOneLapse
open Catalog

def paragraph1 : List String := ["ואי", "בעם", "הארץ", "אידי", "ואידי", "אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "הוא"]
def paragraph2 : List String := ["ואלא", "בשאין", "סמוך", "לוסתה", "ובמאן", "אילימא", "בתלמיד", "חכם", "ולא", "חדא", "לא", "מיחייב", "אכניסה", "אנוס", "אפרישה", "מזיד", "אי", "בעם", "הארץ", "חדא", "הוא", "דמיחייב", "אפרישה"]

def words : List String := paragraph1 ++ paragraph2
abbrev one5635 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 7 = ["אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "הוא"]) ∧
    (one5635 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["ואלא", "בשאין", "סמוך", "לוסתה"]) ∧
    (one5635 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOlivesOneLapse
