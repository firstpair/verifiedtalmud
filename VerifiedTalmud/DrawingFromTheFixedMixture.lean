import VerifiedTalmud.Catalog
/-! 73a:9. Assume genuine separation for this branch. This counts animals before selection. The reply treats deliberate withdrawal as fixed. Exclude only the stated majority inference. -/
namespace Talmud.DrawingFromTheFixedMixture
open Catalog

def words : List String := ["ונמשוך", "ונקרב", "חד", "מינייהו", "ונימא", "כל", "דפריש", "מרובא", "פריש", "נמשוך", "הוה", "לה", "קבוע"]

abbrev inferFit (fixed : Bool) (fit unfit : Nat) := fixed = false ∧ unfit < fit

theorem textualCase (n : Nat) :
    ((words.drop 0).take 9 = ["ונמשוך", "ונקרב", "חד", "מינייהו", "ונימא", "כל", "דפריש", "מרובא", "פריש"]) ∧
    (inferFit false n 1 ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp only [inferFit, true_and]; omega

theorem consequence (n m : Nat) :
    ((words.drop 9).take 4 = ["נמשוך", "הוה", "לה", "קבוע"]) ∧
    (¬ inferFit true n m) := by
  refine ⟨by decide, ?_⟩
  simp [inferFit]

end Talmud.DrawingFromTheFixedMixture
