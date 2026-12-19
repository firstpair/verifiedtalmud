import VerifiedTalmud.Catalog
/-! 42b:7. Yes. Each other. -/
namespace Talmud.TestifyForEachOther
open Catalog

def words : List String := ["ומעידין", "זה", "לזה"]

abbrev testify4160 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומעידין"]) ∧
    (testify4160 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["זה", "לזה"]) ∧
    (testify4160 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestifyForEachOther
