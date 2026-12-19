import VerifiedTalmud.Catalog
/-! 12b:1. Also. Deer and ram. -/
namespace Talmud.DeerAndRamWritten
open Catalog

def words : List String := ["לר'", "שמעון", "נמי", "צבי", "ואיל", "כתיב", "בהו"]

abbrev written4695 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לר'", "שמעון", "נמי"]) ∧
    (written4695 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["צבי", "ואיל", "כתיב", "בהו"]) ∧
    (written4695 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeerAndRamWritten
