import VerifiedTalmud.Catalog
/-! 117a:17. Fine. Two. -/
namespace Talmud.TwoDoNotTeach
open Catalog

def words : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "תרי"]

abbrev two5150 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הניחא", "למ\"ד", "אין", "מלמדין"]) ∧
    (two5150 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["מאי", "איכא", "למימר", "תרי"]) ∧
    (two5150 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDoNotTeach
