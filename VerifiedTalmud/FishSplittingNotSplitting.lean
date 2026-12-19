import VerifiedTalmud.Catalog
/-! 101b:1. Split. Not splitting. -/
namespace Talmud.FishSplittingNotSplitting
open Catalog

def words : List String := ["אלא", "במים", "קל", "הוא", "שהקילו", "חכמים", "במים", "ואמאי", "הא", "איכא", "בקיעת", "דגים", "אלא", "ש\"מ", "בקיעת", "דגים", "לא", "שמה", "בקיעה:"]

abbrev splitting5435 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 4 = ["הא", "איכא", "בקיעת", "דגים"]) ∧
    (splitting5435 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["בקיעת", "דגים", "לא", "שמה", "בקיעה:"]) ∧
    (splitting5435 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishSplittingNotSplitting
