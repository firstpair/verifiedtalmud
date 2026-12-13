import VerifiedTalmud.Catalog

namespace Talmud.AdditionalKetubah
open Catalog

/- SOURCE: Ketubot 104b:6.
MODELING: Rav’s reported distinction in the waiver case. Model only the two specified principal amounts, with the additional amount still collectible. -/

def account (p : Person) (principal : Nat) (supplement : Nat) (total : Nat) (retained : Nat) := p=rav ∧ (principal=100 ∨ principal=200) ∧ total=principal+supplement ∧ retained=supplement

theorem recoverPrincipal (principal : Nat) (supplement : Nat) (total : Nat) (retained : Nat) : account rav principal supplement total retained → (total-retained=100 ↔ principal=100) ∧ (total-retained=200 ↔ principal=200) := by
  unfold account at *
  grind

theorem positiveResidual (principal : Nat) (supplement : Nat) (total : Nat) (retained : Nat) : account rav principal supplement total retained → (total>principal ↔ retained>0) := by
  unfold account at *
  grind

end Talmud.AdditionalKetubah
