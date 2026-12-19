import VerifiedTalmud.Catalog
/-! 31a:1. Any. Whichever. -/
namespace Talmud.AscendWhichever
open Catalog

def words : List String := ["לאיזה", "שירצו", "יעלו"]

abbrev choose4472 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לאיזה"]) ∧
    (choose4472 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["שירצו", "יעלו"]) ∧
    (choose4472 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AscendWhichever
