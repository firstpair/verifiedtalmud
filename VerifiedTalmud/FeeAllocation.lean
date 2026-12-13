import VerifiedTalmud.Catalog
/-! 9:4:3. Compare the fixed-fee split in the teaching and in Yohanan’s advice. Other payer labels remain distinct. -/
namespace Talmud.FeeAllocation
open Catalog

inductive Pay where | ketuba | estate | husband deriving DecidableEq
def charge (p : Person) (fixedFee : Bool) : Pay :=
  if fixedFee then .ketuba else if p = «rabbi-yochanan-b-napacha» then .husband else .estate
theorem classification (b : Bool) :
    (charge «rabban-shimon-b-gamliel-(ii)» b = .ketuba ↔ b = true) ∧
    (charge «rabbi-yochanan-b-napacha» b = .ketuba ↔ b = true) := by cases b <;> decide
theorem agreement (a b : Bool) : charge «rabban-shimon-b-gamliel-(ii)» a = charge «rabbi-yochanan-b-napacha» b ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

end Talmud.FeeAllocation
