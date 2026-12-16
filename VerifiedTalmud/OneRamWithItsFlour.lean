import VerifiedTalmud.Catalog
/-! 45b:1. Use one ephah per ram in the case described. Among positive counts only one has the full complement. For several rams one ephah leaves a positive deficit. The passage prefers one complete offering. -/
namespace Talmud.OneRamWithItsFlour
open Catalog

def words : List String := ["אילים", "מרובין", "ולא", "היה", "להן", "איפתן", "יביאו", "איל", "אחד", "ואיפתו", "ולא", "יקרבו", "כולם", "בלא", "איפות:"]

abbrev supplied134 (rams ephahs : Nat) := rams ≤ ephahs

theorem textualCase (n : Nat) :
    ((words.drop 6).take 4 = ["יביאו", "איל", "אחד", "ואיפתו"]) ∧
    (0 < n → (supplied134 n 1 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold supplied134
  omega

theorem consequence (n : Nat) :
    ((words.drop 10).take 5 = ["ולא", "יקרבו", "כולם", "בלא", "איפות:"]) ∧
    (1 < n → ¬ supplied134 n 1 ∧ 0 < n-1) := by
  refine ⟨by decide, ?_⟩
  unfold supplied134
  omega

end Talmud.OneRamWithItsFlour
