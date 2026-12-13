import VerifiedTalmud.Catalog
/-! 37a:1. The numerical reservation in Rabbi Meir’s hundred-log case. This is an accounting calculation, separate from the dispute over deferred designation. -/
namespace Talmud.WineWithdrawalLimit
open Catalog

def sufficient (p : Person) (used : Nat) := p = «rabbi-meir» ∧ used + 2 + 10 + 9 ≤ 100


theorem ceiling (d : Nat) :
    sufficient «rabbi-meir» d ↔ d ≤ 79 := by simp [sufficient] <;> omega

theorem combined (d k : Nat) (h : sufficient «rabbi-meir» d) :
    sufficient «rabbi-meir» (d+k) ↔ k ≤ 79 - d := by simp [sufficient] at *; omega

end Talmud.WineWithdrawalLimit
