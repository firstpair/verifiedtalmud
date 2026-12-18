import VerifiedTalmud.Catalog
/-! 47b:1. The flag says whether it is the protuberance above the womb. No. -/
namespace Talmud.TheMonsPubis
open Catalog

def words : List String := ["הכף"]

abbrev region2547 (protuberance : Bool) : Bool := protuberance

theorem textualCase  :
    ((words.drop 0).take 1 = ["הכף"]) ∧
    (region2547 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["הכף"]) ∧
    (region2547 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMonsPubis
