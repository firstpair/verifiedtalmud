import VerifiedTalmud.Catalog

namespace Talmud.LunarPanel
open Catalog

/- SOURCE: Ketubot 21b:8–9.
MODELING: Track Safra’s new moon comparison before Rav distinguishes document ratification. Two observers leave the bench to testify. -/

def panel (p : Person) (observed : Nat) (stand : Nat) (added : Nat) (seated : Nat) := p=«rav-safra» ∧ observed=3 ∧ stand=2 ∧ seated+stand=observed+added

theorem shortBench (observed : Nat) (stand : Nat) (added : Nat) (seated : Nat) : panel «rav-safra» observed stand added seated → added=0 → seated=1 := by
  unfold panel at *
  grind

theorem restoration (observed : Nat) (stand : Nat) (added : Nat) (seated : Nat) : panel «rav-safra» observed stand added seated → (seated=3 ↔ added=2) := by
  unfold panel at *
  grind

end Talmud.LunarPanel
