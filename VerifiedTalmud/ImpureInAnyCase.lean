import VerifiedTalmud.Catalog
/-! 8b:1. “He shall be impure”, whatever the manner. Yes. -/
namespace Talmud.ImpureInAnyCase
open Catalog

def words : List String := ["טמא", "יהיה", "מ\"מ"]

abbrev impure3008 (manner : Nat) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["טמא", "יהיה"]) ∧
    (impure3008 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["מ\"מ"]) ∧
    (impure3008 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureInAnyCase
