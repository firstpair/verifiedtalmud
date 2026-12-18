import VerifiedTalmud.Catalog
/-! 23b:1. The flag says whether it is the haftara. Not needed. -/
namespace Talmud.NoCorrespondingVerses
open Catalog

def words : List String := ["כנגדו", "נמי", "לא", "בעי"]

abbrev needed3225 (haftara : Bool) : Bool := !haftara

theorem textualCase  :
    ((words.drop 0).take 1 = ["כנגדו"]) ∧
    (needed3225 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["נמי", "לא", "בעי"]) ∧
    (needed3225 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoCorrespondingVerses
