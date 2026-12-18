import VerifiedTalmud.Catalog
/-! 67b:13. The flag says whether a baraita is cited. No. -/
namespace Talmud.ObjectionOnTheCamps
open Catalog

def words : List String := ["מיתיבי"]

abbrev objected2770 (baraita : Bool) : Bool := baraita

theorem textualCase  :
    ((words.drop 0).take 1 = ["מיתיבי"]) ∧
    (objected2770 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מיתיבי"]) ∧
    (objected2770 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObjectionOnTheCamps
