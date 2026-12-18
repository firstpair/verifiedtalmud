import VerifiedTalmud.Catalog
/-! 32b:1. Two meanings; the flag says whether it concerns a bill of divorce. The effective one for each. -/
namespace Talmud.TwoMeaningsOfVoid
open Catalog

def words : List String := ["שתי", "לשונות", "משמע", "משמע", "דבטל", "ומשמע", "דליבטיל", "גבי", "גט", "לישנא", "דמהני", "ביה", "קאמר", "גבי", "מתנה", "לישנא", "דמהני", "בה", "קאמר"]

abbrev meaning2749 (divorce : Bool) : String := if divorce then "will be void" else "was void"

theorem textualCase  :
    ((words.drop 0).take 7 = ["שתי", "לשונות", "משמע", "משמע", "דבטל", "ומשמע", "דליבטיל"]) ∧
    (meaning2749 true ≠ meaning2749 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["גבי", "גט", "לישנא", "דמהני", "ביה", "קאמר"]) ∧
    (meaning2749 true = "will be void") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMeaningsOfVoid
