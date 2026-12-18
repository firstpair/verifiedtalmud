import VerifiedTalmud.Catalog
/-! 73a:1. The flag says whether regarded as cut. Like severed. -/
namespace Talmud.RegardedAsCut
open Catalog

def words : List String := ["כחתוך", "דמי"]

abbrev concealed3415 (cut : Bool) : Bool := !cut

theorem textualCase  :
    ((words.drop 0).take 1 = ["כחתוך"]) ∧
    (concealed3415 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דמי"]) ∧
    (concealed3415 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RegardedAsCut
