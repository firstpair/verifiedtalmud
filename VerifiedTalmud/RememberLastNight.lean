import VerifiedTalmud.Catalog
/-! 76b:4. He said. Remember last night. -/
namespace Talmud.RememberLastNight
open Catalog

def words : List String := ["איכא", "דאמרי", "א\"ל", "אידכר", "מאי", "עבדת", "באורתא:"]

abbrev remember4087 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["איכא", "דאמרי", "א\"ל"]) ∧
    (remember4087 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["אידכר", "מאי", "עבדת", "באורתא:"]) ∧
    (remember4087 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RememberLastNight
