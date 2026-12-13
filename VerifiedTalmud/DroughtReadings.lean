import VerifiedTalmud.Catalog
/-! SOURCE Taanit 7b:6–7. MODELING Compare the logical direction of two separate homiletical readings of withheld rain. No claim about weather or empirical causation. -/
namespace Talmud.DroughtReadings
open Catalog

def account (p : Person) (withheld omission speech : Prop) :=
  (p = «rav-chisda» ∧ (withheld → omission)) ∨ (p = «rabbi-shimon-b-pazzi» ∧ (withheld → speech))
theorem difference (w o s : Prop) :
    account «rav-chisda» w o s ∧ ¬account «rabbi-shimon-b-pazzi» w o s ↔ w ∧ o ∧ ¬s := by
  simp [account,show «rav-chisda» ≠ «rabbi-shimon-b-pazzi» by decide,show «rabbi-shimon-b-pazzi» ≠ «rav-chisda» by decide]
  grind
theorem both (o s : Prop) : account «rav-chisda» True o s ∧ account «rabbi-shimon-b-pazzi» True o s ↔ o ∧ s := by
  simp [account,show «rav-chisda» ≠ «rabbi-shimon-b-pazzi» by decide,show «rabbi-shimon-b-pazzi» ≠ «rav-chisda» by decide]
theorem converse : account «rav-chisda» False True True ∧ account «rabbi-shimon-b-pazzi» False True True := by simp [account]

end Talmud.DroughtReadings
