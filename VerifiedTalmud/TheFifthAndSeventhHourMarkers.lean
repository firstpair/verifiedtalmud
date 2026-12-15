import VerifiedTalmud.Catalog
/-! 12b:1. In this argument the two daylight markers are each distinguishable from night. The predicate tests just the marker distinction. Assign east to the fifth and west to the seventh, as the passage does. The distinction excludes confusion in either direction. -/
namespace Talmud.TheFifthAndSeventhHourMarkers
open Catalog

def words : List String := ["אלא", "בין", "יממא", "לליליא", "לא", "טעו", "אינשי", "ובדין", "הוא", "דניתיב", "לקמיה", "טפי", "אלא", "שבה'", "חמה", "במזרח", "ובז'", "חמה", "במערב"]

inductive Marker where | dark | east | west deriving DecidableEq
abbrev confusable (x y : Marker) := decide (x = y)

theorem textualCase  :
    ((words.drop 1).take 6 = ["בין", "יממא", "לליליא", "לא", "טעו", "אינשי"]) ∧
    (confusable .dark .east = false ∧ confusable .dark .west = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["שבה'", "חמה", "במזרח", "ובז'", "חמה", "במערב"]) ∧
    (confusable .east .west = false ∧ confusable .west .east = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFifthAndSeventhHourMarkers
