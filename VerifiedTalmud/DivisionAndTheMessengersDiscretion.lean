import VerifiedTalmud.Catalog
/-! 94b:6. Assume the two sets of heirs exhaust the fund and use indivisible units. Equal shares are then uniquely determined. For a positive even fund, awarding the whole to one claimant preserves the total while differing from equal division. The model illustrates the messenger’s latitude. -/
namespace Talmud.DivisionAndTheMessengersDiscretion
open Catalog

def words : List String := ["תנאי", "היא", "דתניא", "וחכמים", "אומרים", "יחלוקו", "וכאן", "אמרו", "מה", "שירצה", "השליש", "יעשה"]

abbrev allocation173 (amount first second : Nat) := first + second = amount

theorem textualCase (n x y : Nat) :
    ((words.drop 3).take 3 = ["וחכמים", "אומרים", "יחלוקו"]) ∧
    (allocation173 (2*n) x y → (x = y ↔ x = n ∧ y = n)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation173
  omega

theorem consequence (n : Nat) :
    ((words.drop 6).take 6 = ["וכאן", "אמרו", "מה", "שירצה", "השליש", "יעשה"]) ∧
    (0 < n → allocation173 (2*n) (2*n) 0 ∧ 2*n ≠ n) := by
  refine ⟨by decide, ?_⟩
  unfold allocation173
  omega

end Talmud.DivisionAndTheMessengersDiscretion
