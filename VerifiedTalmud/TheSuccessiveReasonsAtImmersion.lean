import VerifiedTalmud.Catalog
/-! 46a:11. Loosening addresses contact with water. Tightening addresses the anticipated declaration of freedom. The narrative concludes with a demonstration of continuing service. -/
namespace Talmud.TheSuccessiveReasonsAtImmersion
open Catalog

def words : List String := ["ארפו", "ליה", "כי", "היכי", "דלא", "להוי", "חציצה", "צמצמו", "ליה", "כי", "היכי", "דלא", "לקדים", "ולימא", "להו", "לשם", "בן", "חורין", "אני", "טובל", "בהדי", "דדלי", "רישיה", "ממיא", "אנחו", "ליה", "זולטא", "דטינא", "ארישיה", "ואמרו", "ליה", "זיל", "אמטי", "לבי", "מרך"]

abbrev order367 := ["avoid interposition","forestall declaration","demonstrate service"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["ארפו", "ליה", "כי", "היכי", "דלא", "להוי", "חציצה"] ∧
     (words.drop 7).take 6 = ["צמצמו", "ליה", "כי", "היכי", "דלא", "לקדים"]) ∧
    (order367.take 2 = ["avoid interposition","forestall declaration"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["בהדי", "דדלי", "רישיה", "ממיא"] ∧
     (words.drop 31).take 4 = ["זיל", "אמטי", "לבי", "מרך"]) ∧
    (order367.drop 2 = ["demonstrate service"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSuccessiveReasonsAtImmersion
