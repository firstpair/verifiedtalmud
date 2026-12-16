import VerifiedTalmud.Catalog
/-! 117a:16. Under the suggested linguistic distinction the recipient cannot reach the object unaided. The omitted alternative suits an object within reach. -/
namespace Talmud.PassAcrossTheGap
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "הושיט", "ולא", "תני", "תן", "ש\"מ:"]

abbrev fits504 (pass reachable : Bool) := pass == !reachable

theorem textualCase (r : Bool) :
    ((words.drop 2).take 2 = ["דקתני", "הושיט"]) ∧
    (fits504 true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 4).take 3 = ["ולא", "תני", "תן"]) ∧
    (fits504 false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PassAcrossTheGap
