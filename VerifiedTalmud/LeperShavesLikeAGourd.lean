import VerifiedTalmud.Catalog
/-! 16a:10. The flag says whether he is a leper. A razor over all his flesh. -/
namespace Talmud.LeperShavesLikeAGourd
open Catalog

def words : List String := ["והלכתא", "מגלח", "כדלעת", "דתנן", "בא", "לו", "להקיף", "את", "המצורע", "מעביר", "תער", "על", "כל", "בשרו", "וקתני", "סיפא", "וביום", "השביעי", "מגלחו", "תגלחת", "שניה", "כתגלחת", "ראשונה"]

abbrev wholeBody2694 (leper : Bool) : Bool := leper

theorem textualCase  :
    ((words.drop 0).take 3 = ["והלכתא", "מגלח", "כדלעת"]) ∧
    (wholeBody2694 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["מעביר", "תער", "על", "כל", "בשרו"]) ∧
    (wholeBody2694 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeperShavesLikeAGourd
