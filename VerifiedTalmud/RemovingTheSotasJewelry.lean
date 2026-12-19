import VerifiedTalmud.Catalog
/-! 7b:1. Removed to disgrace her. An Egyptian rope. -/
namespace Talmud.RemovingTheSotasJewelry
open Catalog

def words : List String := ["וקטליאות", "נזמים", "וטבעות", "מעבירין", "ממנה", "כדי", "לנוולה", "ואחר", "כך", "מביא", "חבל", "מצרי", "וקושרו", "למעלה", "מדדיה"]

abbrev removed3764 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["נזמים", "וטבעות", "מעבירין", "ממנה", "כדי", "לנוולה"]) ∧
    (removed3764 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["ואחר", "כך", "מביא", "חבל", "מצרי"]) ∧
    (removed3764 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemovingTheSotasJewelry
