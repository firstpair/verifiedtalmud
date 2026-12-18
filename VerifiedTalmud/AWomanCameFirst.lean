import VerifiedTalmud.Catalog
/-! 32a:1. The flag says whether a woman testified first. A woman came first. -/
namespace Talmud.AWomanCameFirst
open Catalog

def words : List String := ["והכא", "במאי", "עסקינן", "כגון", "דאתאי", "אשה", "מעיקרא"]

abbrev believed2903 (womanFirst : Bool) : Bool := !womanFirst

theorem textualCase  :
    ((words.drop 0).take 3 = ["והכא", "במאי", "עסקינן"]) ∧
    (believed2903 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["כגון", "דאתאי", "אשה", "מעיקרא"]) ∧
    (believed2903 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AWomanCameFirst
