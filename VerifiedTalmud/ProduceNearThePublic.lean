import VerifiedTalmud.Catalog
/-! 21b:1. The flag says whether the produce was placed near the public domain. You cannot bring your produce near and hold my ox liable. -/
namespace Talmud.ProduceNearThePublic
open Catalog

def words : List String := ["בעלמא", "בור", "ברשותו", "פטור", "ושאני", "הכא", "דאמר", "לאו", "כל", "כמינך", "דמקרבת", "להו", "לפירותך", "לרה\"ר", "ומחייבת", "להו", "לתוראי"]

abbrev oxLiable2985 (nearPublic : Bool) : Bool := !nearPublic

theorem textualCase  :
    ((words.drop 0).take 4 = ["בעלמא", "בור", "ברשותו", "פטור"]) ∧
    (oxLiable2985 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["דמקרבת", "להו", "לפירותך", "לרה\"ר", "ומחייבת", "להו", "לתוראי"]) ∧
    (oxLiable2985 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProduceNearThePublic
