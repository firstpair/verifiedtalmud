import VerifiedTalmud.Catalog
/-! 23a:20. The first flag marks that the judges are fit, the second ordination by the court. Fit judges are treated as ordained experts. He may be rejected; a fit one may not. -/
namespace Talmud.FitJudgesLikeExperts
open Catalog

def words : List String := ["ה\"ק", "אבל", "אם", "היו", "כשרין", "נעשו", "כמומחין", "מפי", "ב\"ד", "ואינו", "יכול", "לפוסלן"]

abbrev canReject (fit ordained : Bool) : Bool := !fit && !ordained

theorem textualCase (o : Bool) :
    ((words.drop 1).take 8 = ["אבל", "אם", "היו", "כשרין", "נעשו", "כמומחין", "מפי", "ב\"ד"]) ∧
    (canReject true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 9).take 3 = ["ואינו", "יכול", "לפוסלן"]) ∧
    (canReject false false = true ∧ canReject true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitJudgesLikeExperts
