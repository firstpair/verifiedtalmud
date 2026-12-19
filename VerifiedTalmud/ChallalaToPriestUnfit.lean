import VerifiedTalmud.Catalog
/-! 67a:6. Cannot teach. Not fit. -/
namespace Talmud.ChallalaToPriestUnfit
open Catalog

def words : List String := ["וניתנייה", "בהדיא", "משום", "דלא", "מתני", "לה", "היכי", "ניתני", "כהנת", "ולויה", "וישראלית", "וחללה", "שנשאת", "לכהן", "לוי", "וישראל", "וחללה", "לכהן", "מי", "חזיא"]

abbrev fit4941 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 4 = ["משום", "דלא", "מתני", "לה"]) ∧
    (fit4941 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["וחללה", "לכהן", "מי", "חזיא"]) ∧
    (fit4941 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallalaToPriestUnfit
