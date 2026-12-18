import VerifiedTalmud.Catalog
/-! 48a:22. Rabbi Shimon poses the analogy at 48a:21. The Rabbis distinguish numerous residents from three people. Track the risk remaining when mutual warning is unavailable. The aligned explanation gives the ability of the three individuals to warn each other as the practical reason. This is a model of the reply, without a general numerical cutoff. -/
namespace Talmud.TheReplyToTheComparisonWithThreeCourtyards
open Catalog

def words : List String := ["ורבנן", "התם", "אוושי", "דיורין", "הכא", "לא", "אוושי", "דיורין:"]

abbrev concern1568 (many canWarn : Bool) := many && !canWarn
def inPassage (p : Person) : Bool := [«shimon-bar-yochai»].contains p

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 7 = ["התם", "אוושי", "דיורין", "הכא", "לא", "אוושי", "דיורין:"]) ∧
    (concern1568 true w ≠ concern1568 false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["ורבנן", "התם", "אוושי", "דיורין", "הכא", "לא", "אוושי", "דיורין:"]) ∧
    (concern1568 n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheReplyToTheComparisonWithThreeCourtyards
