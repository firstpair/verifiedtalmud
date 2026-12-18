import VerifiedTalmud.Catalog
/-! 48b:15. Once partners divide, no oath without a definite claim; the flag says whether the oath is rabbinic. The question is resolved at 48b:18: it may. -/
namespace Talmud.ExtendingRabbinicOaths
open Catalog

def words : List String := ["חלקו", "השותפין", "והאריסין:", "איבעיא", "להו", "מהו", "לגלגל", "בדרבנן"]

abbrev extend2377 (rabbinic : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["חלקו", "השותפין", "והאריסין:"]) ∧
    (extend2377 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["איבעיא", "להו", "מהו", "לגלגל", "בדרבנן"]) ∧
    (extend2377 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtendingRabbinicOaths
