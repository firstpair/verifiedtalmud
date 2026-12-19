import VerifiedTalmud.Catalog
/-! 82a:5. Mixed. Only hot. -/
namespace Talmud.StudentMixedForMaster
open Catalog

def words : List String := ["והא", "לא", "דמיא", "אלא", "לתלמיד", "שמזג", "לרבו", "בין", "בחמין", "בין", "בצונן", "אמר", "לו", "אל", "תמזוג", "לי", "אלא", "חמין"]

abbrev like5187 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 7 = ["לתלמיד", "שמזג", "לרבו", "בין", "בחמין", "בין", "בצונן"]) ∧
    (like5187 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אל", "תמזוג", "לי", "אלא", "חמין"]) ∧
    (like5187 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StudentMixedForMaster
