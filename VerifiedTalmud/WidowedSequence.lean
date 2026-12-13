import VerifiedTalmud.Catalog

namespace Talmud.WidowedSequence
open Catalog

/- SOURCE: Yevamot 32a:6–7.
MODELING: Model the two-brother case in distinct time units. A sister relationship at the first death creates a lasting bar, unlike a test of present relationship alone. No other barriers modeled. -/

def historical (firstDeath : Nat) (secondDeath : Nat) (now : Nat) := firstDeath≤now ∧ firstDeath<secondDeath

def current (firstDeath : Nat) (secondDeath : Nat) (now : Nat) := firstDeath≤now ∧ now<secondDeath

theorem afterBothEvents (firstDeath : Nat) (secondDeath : Nat) (now : Nat) : ¬(historical firstDeath secondDeath now ↔ current firstDeath secondDeath now) ↔ firstDeath<secondDeath ∧ secondDeath≤now := by
  unfold historical current at *
  grind

theorem monotonicityOfTheBar (firstDeath : Nat) (secondDeath : Nat) (now : Nat) : current firstDeath secondDeath now → ∀ n, now≤n → historical firstDeath secondDeath n := by
  unfold historical current at *
  grind

end Talmud.WidowedSequence
