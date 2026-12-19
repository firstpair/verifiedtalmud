import VerifiedTalmud.Catalog
/-! 61a:1. About hidden items. Hidden and one other. -/
namespace Talmud.HiddenInFire
open Catalog

def words : List String := ["אלא", "למ\"ד", "טמון", "באש", "קמיבעיא", "ליה", "מאי", "איבעי", "ליה", "קראי", "אמר", "לך", "טמון", "וחדא", "מהנך", "קמיבעיא", "ליה"]

abbrev asked4169 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אלא", "למ\"ד", "טמון", "באש", "קמיבעיא", "ליה"]) ∧
    (asked4169 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["טמון", "וחדא", "מהנך", "קמיבעיא", "ליה"]) ∧
    (asked4169 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiddenInFire
