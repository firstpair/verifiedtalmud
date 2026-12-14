import VerifiedTalmud.Catalog

namespace Talmud.ExpressSafekeeping
open Catalog

/- SOURCE: Bava Kamma 48b:16–17.
MODELING: Use the final-clause inference assigned to Rabbi at this point. Permission is fixed and accepts means an explicit undertaking. No later harmonization assumed. -/

def rule (p : Person) (accepts : Prop) (host : Prop) (owner : Prop) := p=rabi ∧ (accepts → host ∧ ¬owner) ∧ (¬accepts → owner ∧ ¬host)

theorem recoverTheTerms (accepts : Prop) (host : Prop) (owner : Prop) : rule rabi accepts host owner → (owner ↔ ¬accepts) := by
  unfold rule at *
  grind

theorem impactOfAcceptance (accepts : Prop) (host : Prop) (owner : Prop) : rule rabi accepts host owner → ∀ x y : Prop, rule rabi (¬accepts) x y → (x ↔ ¬host) ∧ (y ↔ ¬owner) := by
  unfold rule at *
  grind

end Talmud.ExpressSafekeeping
