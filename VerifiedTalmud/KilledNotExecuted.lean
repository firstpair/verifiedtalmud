import VerifiedTalmud.Catalog
/-! 5b:10. The flag says whether the victim was killed; executed. Not executed. -/
namespace Talmud.KilledNotExecuted
open Catalog

def words : List String := ["גמ׳", "תנא", "בריבי", "אומר", "לא", "הרגו", "נהרגין", "הרגו", "אין", "נהרגין", "אמר", "אביו", "בני", "לאו", "קל", "וחומר", "הוא"]

abbrev executed4734 (killed : Bool) : Bool := !killed

theorem textualCase  :
    ((words.drop 4).take 3 = ["לא", "הרגו", "נהרגין"]) ∧
    (executed4734 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["הרגו", "אין", "נהרגין"]) ∧
    (executed4734 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KilledNotExecuted
