import VerifiedTalmud.Catalog
/-! 45b:13. The flag says whether a baraita is cited against it. No. -/
namespace Talmud.AnObjectionRaised
open Catalog

def words : List String := ["מיתיבי"]

abbrev objected2580 (baraita : Bool) : Bool := baraita

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיתיבי"]) ∧
    (objected2580 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מיתיבי"]) ∧
    (objected2580 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnObjectionRaised
