import VerifiedTalmud.Catalog
/-! 23b:15. Asked. Verse. -/
namespace Talmud.VerseSays
open Catalog

def words : List String := ["גמ׳", "מאי", "טעמא", "דאמר", "קרא"]

abbrev verse5127 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 2 = ["מאי", "טעמא"]) ∧
    (verse5127 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["דאמר", "קרא"]) ∧
    (verse5127 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerseSays
