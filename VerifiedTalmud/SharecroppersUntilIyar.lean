import VerifiedTalmud.Catalog
/-! 73a:12. To the sharecropper; months 1 Nisan, 2 Iyar. It costs them. -/
namespace Talmud.SharecroppersUntilIyar
open Catalog

def words : List String := ["אמר", "להו", "אתון", "קא", "עבדיתון", "שלא", "כדין", "ארעא", "לאריס", "משתעבד", "אי", "אתון", "מסלקיתו", "להו", "בניסן", "מפסידתו", "להו", "בכמה", "אנא", "נטרנא", "להו", "עד", "אייר", "ומרווחנא", "להו", "בכמה"]

abbrev profit2734 (month : Nat) : Bool := month ≥ 2

theorem textualCase  :
    ((words.drop 7).take 3 = ["ארעא", "לאריס", "משתעבד"]) ∧
    (profit2734 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["אי", "אתון", "מסלקיתו", "להו", "בניסן", "מפסידתו", "להו", "בכמה"]) ∧
    (profit2734 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharecroppersUntilIyar
