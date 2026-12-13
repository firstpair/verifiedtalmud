import VerifiedTalmud.Catalog

namespace Talmud.OceanRiskAccounts
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:6:6.
MODELING: For the bracketed seaborne venture of a hundred dinars, compare the agreed return of twenty with actual profit. Exclude loss of principal, for which a separate sharing rule is mentioned. Do not choose between the two attributions of permission. -/

def risk (actual : Nat) (shortfall : Nat) (excess : Nat) := shortfall=20-actual ∧ excess=actual-20

theorem netAdjustment (actual : Nat) (shortfall : Nat) (excess : Nat) : risk actual shortfall excess → actual+shortfall=20+excess := by
  unfold risk at *
  grind

theorem noSimultaneousClaims (actual : Nat) (shortfall : Nat) (excess : Nat) : risk actual shortfall excess → ¬(0<shortfall ∧ 0<excess) ∧ (shortfall=0 ∧ excess=0 ↔ actual=20) := by
  unfold risk at *
  grind

end Talmud.OceanRiskAccounts
