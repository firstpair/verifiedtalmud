import VerifiedTalmud.Catalog
/-! 6b:4. Limit the model to the dates explicitly entertained by the question. Measure days elapsed to the same later date t with a consistent endpoint convention. -/
namespace Talmud.FourthAndFifthAsAlternativeDates
open Catalog

def words : List String := ["ממאי", "דבריש", "ירחא", "קאי", "דילמא", "בארבעה", "בירחא", "או", "בחמשה", "בירחא", "קאי"]

abbrev candidate (day : Nat) := day = 1 ∨ day = 4 ∨ day = 5

theorem textualCase (n : Nat) :
    ((words.drop 0).take 11 = ["ממאי", "דבריש", "ירחא", "קאי", "דילמא", "בארבעה", "בירחא", "או", "בחמשה", "בירחא", "קאי"]) ∧
    (candidate n ∧ n ≠ 1 ↔ 4 ≤ n ∧ n ≤ 5) := by
  refine ⟨by decide, ?_⟩
  unfold candidate
  omega

theorem consequence (n t : Nat) :
    ((words.drop 4).take 7 = ["דילמא", "בארבעה", "בירחא", "או", "בחמשה", "בירחא", "קאי"]) ∧
    (5 ≤ t → candidate n → n ≠ 1 → (t-1)-(t-n) = 3 ∨ (t-1)-(t-n) = 4) := by
  refine ⟨by decide, ?_⟩
  unfold candidate
  omega

end Talmud.FourthAndFifthAsAlternativeDates
