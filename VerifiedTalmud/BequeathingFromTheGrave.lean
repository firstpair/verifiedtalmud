import VerifiedTalmud.Catalog
/-! 44b:1. After death; the flag says whether the brother is paternal. His paternal brother. -/
namespace Talmud.BequeathingFromTheGrave
open Catalog

def words : List String := ["בקבר", "להנחיל", "לאחיו", "מן", "האב"]

abbrev bequeaths3211 (paternal : Bool) : Bool := paternal

theorem textualCase  :
    ((words.drop 0).take 1 = ["בקבר"]) ∧
    (bequeaths3211 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["להנחיל", "לאחיו", "מן", "האב"]) ∧
    (bequeaths3211 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BequeathingFromTheGrave
