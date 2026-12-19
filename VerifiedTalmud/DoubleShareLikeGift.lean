import VerifiedTalmud.Catalog
/-! 127b:8. Double share. Could give. -/
namespace Talmud.DoubleShareLikeGift
open Catalog

def words : List String := ["למאי", "הלכתא", "למיתבא", "לו", "פי", "שנים", "לא", "יהא", "אלא", "אחר", "אילו", "בעי", "למיתבא", "ליה", "במתנה", "מי", "לא", "יהיב", "ליה"]

abbrev gives4919 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["למאי", "הלכתא", "למיתבא", "לו", "פי", "שנים"]) ∧
    (gives4919 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["אילו", "בעי", "למיתבא", "ליה", "במתנה", "מי", "לא", "יהיב", "ליה"]) ∧
    (gives4919 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleShareLikeGift
