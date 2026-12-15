import VerifiedTalmud.Catalog
/-! 15a:4. Use common value units and hold the true value fixed. Redemption below that amount exposes the treasury to loss. Represent underestimation and overestimation by reversing the arguments. The comparison rests on possible error when property enters or leaves consecration. -/
namespace Talmud.ValuationRiskInBothDirections
open Catalog

def words : List String := ["א\"ל", "סברא", "הוא", "מה", "לי", "עיולי", "מה", "לי", "אפוקי", "אפוקי", "מ\"ט", "דילמא", "טעי", "עיולי", "נמי", "דילמא", "טעי:"]

abbrev shortfall (value assessment : Nat) := value - assessment
abbrev errorPossible (value assessment : Nat) := assessment ≠ value

theorem textualCase (v a : Nat) :
    ((words.drop 3).take 6 = ["מה", "לי", "עיולי", "מה", "לי", "אפוקי"] ∧
     (words.drop 9).take 4 = ["אפוקי", "מ\"ט", "דילמא", "טעי"]) ∧
    (0 < shortfall v a ↔ a < v) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (v a : Nat) :
    ((words.drop 13).take 4 = ["עיולי", "נמי", "דילמא", "טעי:"]) ∧
    (errorPossible v a ↔ 0 < shortfall v a ∨ 0 < shortfall a v) := by
  refine ⟨by decide, ?_⟩
  unfold errorPossible shortfall
  omega

end Talmud.ValuationRiskInBothDirections
