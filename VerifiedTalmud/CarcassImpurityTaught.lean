import VerifiedTalmud.Catalog
/-! 77b:1. If. Taught. -/
namespace Talmud.CarcassImpurityTaught
open Catalog

def words : List String := ["אי", "לטומאת", "נבלות", "תנינא"]

abbrev taught5605 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אי", "לטומאת"]) ∧
    (taught5605 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["נבלות", "תנינא"]) ∧
    (taught5605 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassImpurityTaught
