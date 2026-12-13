import VerifiedTalmud.Catalog

namespace Talmud.DriversIncome
open Catalog

/- SOURCE: Ketubot 62b:2.
MODELING: An additive illustration of Abaye’s comparison. One kav plus a companionship premium is strictly preferred to ten kav. No universal utility claim. -/

def preference (p : Person) (unit : Nat) (bonus : Nat) := p=abaye ∧ unit+bonus>10*unit

theorem premiumBound (unit : Nat) (bonus : Nat) : preference abaye unit bonus ↔ 9*unit<bonus := by
  unfold preference at *
  grind

theorem indifferenceBoundary (unit : Nat) (bonus : Nat) : preference abaye unit bonus → (¬preference abaye unit (bonus-1) ↔ bonus=9*unit+1) := by
  unfold preference at *
  grind

end Talmud.DriversIncome
