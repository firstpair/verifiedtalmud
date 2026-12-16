import VerifiedTalmud.Catalog
/-! 36b:7–8. The priest claims a blemish at transfer. Rafram gave the animal unblemished. The later injury cannot change that initial condition. Model a second independent report. The first discrepancy remains possible under either truth value of the second, explaining the refusal to generalize. -/
namespace Talmud.TheDonorRecognizesHisOwnFirstborn
open Catalog

def paragraph7 : List String := ["רפרם", "בפומבדיתא", "הוה", "ליה", "בוכרא", "ויהביה", "ליה", "לכהן", "בלא", "מומא", "אזל", "שדא", "ביה", "מומא", "יומא", "חד", "חלש", "בעיניה", "אייתיה", "לקמיה", "א\"ל", "בכור", "זה", "נתן", "לי", "ישראל", "במומו", "ארפסיניה", "לעיניה", "חזייה", "בשקריה", "א\"ל", "לאו", "אנא", "דיהיבתיה", "לך"]
def paragraph8 : List String := ["ואפ\"ה", "לא", "חש", "לה", "למילתא", "האי", "הוא", "דחציף", "כ\"ע", "לא", "חציפי"]

def words : List String := paragraph7 ++ paragraph8
abbrev contradicted133 (originallyBlemished claimedBlemished : Bool) := originallyBlemished != claimedBlemished

theorem textualCase  :
    ((words.drop 5).take 5 = ["ויהביה", "ליה", "לכהן", "בלא", "מומא"] ∧
     (words.drop 21).take 6 = ["בכור", "זה", "נתן", "לי", "ישראל", "במומו"]) ∧
    (contradicted133 false true = true ∧ contradicted133 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Bool) :
    ((words.drop 41).take 6 = ["האי", "הוא", "דחציף", "כ\"ע", "לא", "חציפי"]) ∧
    (contradicted133 false true = true ∧ contradicted133 false x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheDonorRecognizesHisOwnFirstborn
