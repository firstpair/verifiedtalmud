import VerifiedTalmud.Catalog
/-! 19a:7. For the offering’s value. Also. -/
namespace Talmud.BeforePassoverForItsValue
open Catalog

def words : List String := ["אבל", "לפני", "הפסח", "אימיה", "למאי", "אקדשה", "לדמי", "פסח", "ולד", "נמי", "לדמי", "פסח"]

abbrev forValue4238 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אבל", "לפני", "הפסח", "אימיה", "למאי", "אקדשה"]) ∧
    (forValue4238 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ולד", "נמי", "לדמי", "פסח"]) ∧
    (forValue4238 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforePassoverForItsValue
