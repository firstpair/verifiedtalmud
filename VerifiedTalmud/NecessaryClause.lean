import VerifiedTalmud.Catalog
/-! 43a:27. Yes. Yes. -/
namespace Talmud.NecessaryClause
open Catalog

def words : List String := ["איצטריך"]

abbrev needed4964 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איצטריך"]) ∧
    (needed4964 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["איצטריך"]) ∧
    (needed4964 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NecessaryClause
