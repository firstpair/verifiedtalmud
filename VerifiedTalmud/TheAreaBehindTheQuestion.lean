import VerifiedTalmud.Catalog
/-! 23b:4. The question concerns the Tabernacle courtyard. The answer immediately following supplies a rectangle of one hundred by fifty cubits, equivalent in area to two fifty-cubit squares. The geometric question is illustrated using the dimensions in the ensuing derivation. A square of side seventy leaves a remainder. -/
namespace Talmud.TheAreaBehindTheQuestion
open Catalog

def words : List String := ["מנא", "הני", "מילי"]

abbrev area583 := 100 * 50
abbrev fits583 (side : Nat) := side * side ≤ area583

theorem textualCase  :
    ((words.drop 0).take 3 = ["מנא", "הני", "מילי"]) ∧
    (area583 = 2 * (50 * 50)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["מנא", "הני", "מילי"]) ∧
    (fits583 70 ∧ ¬ fits583 71 ∧ area583 - 70*70 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAreaBehindTheQuestion
