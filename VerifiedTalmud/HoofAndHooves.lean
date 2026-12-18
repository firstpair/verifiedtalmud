import VerifiedTalmud.Catalog
/-! 68b:8. Two teachings. Cut location and the absorbed fetus. -/
namespace Talmud.HoofAndHooves
open Catalog

def words : List String := ["והא", "תרי", "קראי", "קא", "נסיב", "לה", "מאי", "לאו", "חד", "לאבר", "וחד", "למקום", "חתך", "לא", "חד", "למקום", "חתך", "וחד", "לקלוט", "במעי", "פרה"]

abbrev verses3241 : List String := ["cut location","absorbed in the cow"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["והא", "תרי", "קראי", "קא", "נסיב", "לה"]) ∧
    (verses3241.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["לא", "חד", "למקום", "חתך", "וחד", "לקלוט", "במעי", "פרה"]) ∧
    (verses3241.getLast? = some "absorbed in the cow") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoofAndHooves
