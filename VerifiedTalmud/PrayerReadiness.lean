import VerifiedTalmud.Catalog

namespace Talmud.PrayerReadiness
open Catalog

/- SOURCE: Berakhot 30b:8–9.
MODELING: The two reports from Huna and Hisda are not individually assigned. Compare readiness after abstract waiting thresholds without assuming a difference in practice. -/

def robust (p q : Person) (pleading : Nat) (beseeching : Nat) (waited : Nat) := p=«rav-huna» ∧ q=«rav-chisda» ∧ waited≥pleading ∧ waited≥beseeching

theorem bindingDelay (pleading : Nat) (beseeching : Nat) (waited : Nat) : pleading≤beseeching → (robust «rav-huna» «rav-chisda» pleading beseeching waited ↔ waited≥beseeching) := by
  unfold robust at *
  grind

theorem firstAdequateTick (pleading : Nat) (beseeching : Nat) (waited : Nat) : ¬robust «rav-huna» «rav-chisda» pleading beseeching waited → robust «rav-huna» «rav-chisda» pleading beseeching (waited+1) → waited+1=pleading ∨ waited+1=beseeching := by
  unfold robust at *
  grind

end Talmud.PrayerReadiness
