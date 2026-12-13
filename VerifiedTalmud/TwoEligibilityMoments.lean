import VerifiedTalmud.Catalog

namespace Talmud.TwoEligibilityMoments
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:6:3.
MODELING: Follow the bracketed service-time reading rather than the variant repeating meal time. Assume a single transition to eligibility, which then persists. The contrast concerns the argument heard before Ila. -/

def early (ready : Nat) (service : Nat) := ready≤service

def late (ready : Nat) (meal : Nat) := ready≤meal

theorem criticalInterval (ready : Nat) (service : Nat) (meal : Nat) : late ready meal ∧ ¬early ready service ↔ service<ready ∧ ready≤meal := by
  unfold early late at *
  grind

theorem effectOfOrder (ready : Nat) (service : Nat) (meal : Nat) : service≤meal → (early ready service ∧ late ready meal ↔ early ready service) := by
  unfold early late at *
  grind

end Talmud.TwoEligibilityMoments
