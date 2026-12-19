import VerifiedTalmud.Catalog
/-! 17b:14. Derives. Here. -/
namespace Talmud.ThisTannaFromHere
open Catalog

def words : List String := ["והאי", "תנא", "מייתי", "לה", "מהכא"]

abbrev source4141 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["והאי", "תנא"]) ∧
    (source4141 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מייתי", "לה", "מהכא"]) ∧
    (source4141 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisTannaFromHere
