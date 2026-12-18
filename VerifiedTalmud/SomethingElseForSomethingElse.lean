import VerifiedTalmud.Catalog
/-! 129b:1. The flag says whether it is the euphemism for pig. For “something else”. -/
namespace Talmud.SomethingElseForSomethingElse
open Catalog

def words : List String := ["בדבר", "אחר", "קשה", "לדבר", "אחר"]

abbrev harmful2858 (pig : Bool) : Bool := pig

theorem textualCase  :
    ((words.drop 0).take 2 = ["בדבר", "אחר"]) ∧
    (harmful2858 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["קשה", "לדבר", "אחר"]) ∧
    (harmful2858 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SomethingElseForSomethingElse
