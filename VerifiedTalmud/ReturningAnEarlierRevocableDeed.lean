import VerifiedTalmud.Catalog
/-! 19b:1–5. Test only the authority to return the earlier deed in this reading of the Mishnah. Assume a valid later gift of either type and a revocable first gift. Compare production of both deeds with the undisputed later deed alone. -/
namespace Talmud.ReturningAnEarlierRevocableDeed
open Catalog

def paragraph1 : List String := ["הא", "בבריא", "והא", "בשכיב", "מרע"]
def paragraph2 : List String := ["מתניתין", "דקתני", "הא", "אמר", "תנו", "נותנין", "בשכיב", "מרע", "דבר", "מהדר", "הוא"]
def paragraph3 : List String := ["דאמרינן", "מאי", "איכא", "למימר", "דלמא", "כתבה", "מעיקרא", "להאי", "ואמליך", "ולא", "יהבה", "ניהליה", "והדר", "כתבה", "לאיניש", "אחרינא", "ויהביה", "ניהליה", "השתא", "קא", "הדר", "ביה", "מההוא", "דיהבה", "ניהליה"]
def paragraph4 : List String := ["אי", "במתנת", "בריא", "יהבה", "ליה", "לית", "ליה", "פסידא", "דכי", "נפקא", "תרתי", "בתרייתא", "זכי", "דהא", "הדר", "ביה", "מקמייתא"]
def paragraph5 : List String := ["אי", "במתנת", "שכיב", "מרע", "נמי", "יהבה", "ניהליה", "לית", "בה", "פסידא", "דבתרייתא", "זכי", "דקא", "הדר", "ביה", "מקמייתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev returnDeed (deathbed directs : Bool) := deathbed && directs
abbrev laterWins (revocable bothShown : Bool) := revocable && bothShown

theorem textualCase (d : Bool) :
    ((words.drop 7).take 9 = ["הא", "אמר", "תנו", "נותנין", "בשכיב", "מרע", "דבר", "מהדר", "הוא"]) ∧
    (returnDeed true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (earlierShown : Bool) :
    ((words.drop 41).take 8 = ["אי", "במתנת", "בריא", "יהבה", "ליה", "לית", "ליה", "פסידא"] ∧
     (words.drop 58).take 10 = ["אי", "במתנת", "שכיב", "מרע", "נמי", "יהבה", "ניהליה", "לית", "בה", "פסידא"]) ∧
    ((if earlierShown then laterWins true earlierShown else true) = true) := by
  refine ⟨by decide, ?_⟩
  cases earlierShown <;> decide

end Talmud.ReturningAnEarlierRevocableDeed
