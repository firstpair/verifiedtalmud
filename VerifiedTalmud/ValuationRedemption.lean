import VerifiedTalmud.Catalog
/-! 4a:13. A priest is a counterexample to the proposed restriction on valuations. -/
namespace Talmud.ValuationRedemption
open Catalog

inductive Domain where | redemption | valuation deriving DecidableEq
def member (p : Person) (priest : Bool) (d : Domain) : Prop :=
  p = «abaye» ∧ (d = .valuation ∨ priest = false)
theorem separates (b : Bool) : (member «abaye» b .valuation ∧ ¬ member «abaye» b .redemption) ↔ b = true := by
  cases b <;> simp [member]
theorem converse : (∀ b, member «abaye» b .redemption → member «abaye» b .valuation) ∧
    ¬ (∀ b, member «abaye» b .valuation → member «abaye» b .redemption) := by
  simp [member]

end Talmud.ValuationRedemption
