import VerifiedTalmud.Catalog
/-! 5a:1–2. Amplifications here. Generalizations and details. -/
namespace Talmud.AmplificationsAndRestrictions
open Catalog

def paragraph1 : List String := ["ריבויי", "ומיעוטי"]
def paragraph2 : List String := ["אין", "בעלמא", "כללי", "ופרטי", "דריש", "והכא", "היינו", "טעמא", "כדתנא", "דבי", "ר'", "ישמעאל"]

def words : List String := paragraph1 ++ paragraph2
abbrev method3259 (firstborn : Bool) : String := if firstborn then "amplifications" else "generalizations"

theorem textualCase  :
    ((words.drop 0).take 2 = ["ריבויי", "ומיעוטי"]) ∧
    (method3259 true = "amplifications") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["אין", "בעלמא", "כללי", "ופרטי", "דריש"]) ∧
    (method3259 false = "generalizations") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmplificationsAndRestrictions
