import VerifiedTalmud.Catalog
/-! 11b:10. Rabbis. Not intercalated. -/
namespace Talmud.NoIntercalationTaught
open Catalog

def words : List String := ["ת\"ר", "אין", "מעברין", "את", "השנה"]

abbrev intercalate4966 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ר"]) ∧
    (intercalate4966 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["אין", "מעברין", "את", "השנה"]) ∧
    (intercalate4966 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoIntercalationTaught
