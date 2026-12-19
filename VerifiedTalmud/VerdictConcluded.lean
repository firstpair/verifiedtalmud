import VerifiedTalmud.Catalog
/-! 60a:11. Concluded. The mishna continues. -/
namespace Talmud.VerdictConcluded
open Catalog

def words : List String := ["נגמר", "הדין", "כו':"]

abbrev concluded3619 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נגמר", "הדין"]) ∧
    (concluded3619 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כו':"]) ∧
    (concluded3619 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerdictConcluded
