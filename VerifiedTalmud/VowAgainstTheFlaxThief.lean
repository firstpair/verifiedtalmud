import VerifiedTalmud.Catalog
/-! 48b:1. He vowed to forbid his son any benefit from his property. The first flag is that the father vowed; the second that the son stole. The son acquires the property and passes it on if the grandson becomes a Torah scholar. The first flag is that the son acquires first; the second that the grandson is a scholar. -/
namespace Talmud.VowAgainstTheFlaxThief
open Catalog

def words : List String := ["ההוא", "גברא", "דהוה", "ליה", "ברא", "דהוה", "שמיט", "כיפי", "דכיתנא", "אסרינהו", "לנכסיה", "עליה", "אמרו", "ליה", "ואי", "הואי", "בר", "ברך", "צורבא", "מרבנן", "מאי", "אמר", "להון", "ליקני", "הדין", "ואי", "הואי", "בר", "ברי", "צורבא", "מרבנן", "לקנייה", "מאי"]

abbrev grandsonInherits (sonAcquiresFirst grandsonScholar : Bool) : Bool := sonAcquiresFirst && grandsonScholar
abbrev sonBarred (vowed thief : Bool) : Bool := vowed && thief

theorem textualCase (v : Bool) :
    ((words.drop 9).take 3 = ["אסרינהו", "לנכסיה", "עליה"]) ∧
    (sonBarred true true = true ∧ sonBarred v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    ((words.drop 25).take 7 = ["ואי", "הואי", "בר", "ברי", "צורבא", "מרבנן", "לקנייה"]) ∧
    (grandsonInherits true true = true ∧ grandsonInherits s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowAgainstTheFlaxThief
