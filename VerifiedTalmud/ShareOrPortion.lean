import VerifiedTalmud.Catalog
/-! 63a:2. Half. Asked. -/
namespace Talmud.ShareOrPortion
open Catalog

def words : List String := ["פשיטא", "אמר", "יחלוק", "פלוני", "בנכסי", "פלגא", "תנו", "חלק", "לפלוני", "בנכסי", "מאי"]

abbrev half4163 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["פשיטא", "אמר", "יחלוק", "פלוני", "בנכסי", "פלגא"]) ∧
    (half4163 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["תנו", "חלק", "לפלוני", "בנכסי", "מאי"]) ∧
    (half4163 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShareOrPortion
