import VerifiedTalmud.Catalog
/-! 54b:1. Yes. Whole stones. -/
namespace Talmud.WholeStonesWritten
open Catalog

def words : List String := ["דגייז", "ליה", "אבנים", "שלמות", "כתיב"]

abbrev whole4756 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["דגייז", "ליה"]) ∧
    (whole4756 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אבנים", "שלמות", "כתיב"]) ∧
    (whole4756 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WholeStonesWritten
