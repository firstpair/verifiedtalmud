import VerifiedTalmud.Catalog

namespace Talmud.ReductionWindow
open Catalog

/- SOURCE: Arakhin 24b:5–6.
MODELING: Consider only the common minimum for redemption at a reduced price. It is a necessary time condition, not a claim of entitlement beyond that threshold. -/

def window (a b : Person) (years : Nat) := a=rav ∧ b=«shmuel-(amora)» ∧ 2≤years

theorem finalOpportunity (years : Nat) : window rav «shmuel-(amora)» years ∧ ¬window rav «shmuel-(amora)» (years-1) ↔ years=2 := by
  unfold window at *
  grind

theorem maximumDeferral (years : Nat) (delay : Nat) : window rav «shmuel-(amora)» (years-delay) ↔ delay+2≤years := by
  unfold window at *
  grind

end Talmud.ReductionWindow
