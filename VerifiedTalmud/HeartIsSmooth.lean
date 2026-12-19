import VerifiedTalmud.Catalog
/-! 74b:3. Different. Smooth. -/
namespace Talmud.HeartIsSmooth
open Catalog

def words : List String := ["שאני", "לב", "דשיע"]

abbrev smooth5111 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["שאני", "לב"]) ∧
    (smooth5111 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["דשיע"]) ∧
    (smooth5111 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeartIsSmooth
