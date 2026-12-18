import VerifiedTalmud.Catalog
/-! 69a:5. The flag says whether the mother is the maidservant. A slave has no lineage. -/
namespace Talmud.SlaveHasNoLineage
open Catalog

def words : List String := ["ואי", "אמרת", "לכתחילה", "קאמר", "ממזרת", "נמי", "תינסיב", "לעבדא", "עבד", "אין", "לו", "חייס"]

abbrev free2922 (motherSlave : Bool) : Bool := motherSlave

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואי", "אמרת", "לכתחילה", "קאמר", "ממזרת", "נמי", "תינסיב", "לעבדא"]) ∧
    (free2922 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["עבד", "אין", "לו", "חייס"]) ∧
    (free2922 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveHasNoLineage
