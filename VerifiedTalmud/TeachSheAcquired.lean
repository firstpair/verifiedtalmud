import VerifiedTalmud.Catalog
/-! 49b:1. Yes. She did. -/
namespace Talmud.TeachSheAcquired
open Catalog

def words : List String := ["ותני", "זכתה"]

abbrev acquired4427 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ותני"]) ∧
    (acquired4427 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["זכתה"]) ∧
    (acquired4427 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeachSheAcquired
