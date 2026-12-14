import VerifiedTalmud.Catalog

namespace Talmud.BenefitOrWages
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:4:5.
MODELING: Keep the final alternatives open. Compare the upper bounds as inclusive amounts measured in common units. No ordering of wages and benefit is given. -/

def labor (wages : Nat) (amount : Nat) := amount≤wages

def result (benefit : Nat) (amount : Nat) := amount≤benefit

theorem agreementCriterion (wages : Nat) (benefit : Nat) : (∀ n : Nat, labor wages n ↔ result benefit n) → wages=benefit := by
  unfold labor result
  intro h
  have a:=h wages
  have b:=h benefit
  grind

theorem oneSidedDifference (wages : Nat) (benefit : Nat) (amount : Nat) : labor wages amount ∧ ¬result benefit amount ↔ benefit<amount ∧ amount≤wages := by
  unfold labor result at *
  grind

end Talmud.BenefitOrWages
