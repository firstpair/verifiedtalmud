import VerifiedTalmud.Catalog
/-! 26b:1. A Nasi; the flag says whether he is a Nasi. His offering can change. -/
namespace Talmud.NasiWhoseOfferingChanges
open Catalog

def words : List String := ["בנשיא", "שעשוי", "להשתנות"]

abbrev changes3346 (nasi : Bool) : Bool := nasi

theorem textualCase  :
    ((words.drop 0).take 1 = ["בנשיא"]) ∧
    (changes3346 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["שעשוי", "להשתנות"]) ∧
    (changes3346 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NasiWhoseOfferingChanges
