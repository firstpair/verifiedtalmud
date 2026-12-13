import VerifiedTalmud.Catalog

namespace Talmud.PruningCounts
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:5:9.
MODELING: Restrict the count to the paired act actually discussed. Represent the conclusion of the comparison as inclusion of the shared sowing ground. Whether the additional pruning ground remains distinct is a separate parameter. No ruling about pruning alone or identification of Kahana’s generation is assumed. -/

def pairedCount (p : Person) (common special : Bool) : Nat :=
  if p = «rav-zera» then common.toNat + special.toNat else 0

theorem exactConditions (common special : Bool) :
    pairedCount «rav-zera» common special = 2 ↔ common = true ∧ special = true := by
  cases common <;> cases special <;> decide +revert

theorem distinction (s : Bool) :
    pairedCount «rav-zera» true s ≠ 1 ↔ s = true := by
  cases s <;> decide +revert

theorem inclusionInsufficient :
    ¬ ∃ byCommon : Bool → Nat, ∀ special, byCommon true =
      pairedCount «rav-zera» true special := by
  rintro ⟨f,h⟩
  have a := h false
  have b := h true
  simp [pairedCount] at a b
  omega

theorem omission (a b : Bool) :
    pairedCount «rav-zera» a b = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide +revert

end Talmud.PruningCounts
