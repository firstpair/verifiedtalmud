import VerifiedTalmud.Catalog

namespace Talmud.SeedWarranty
open Catalog
set_option autoImplicit false

/- Two sufficient grounds, taken together as an illustrative minimal extension. -/
def covered (p : Person) (garden stipulation : Prop) :=
  (p = «rabban-shimon-b-gamliel-(ii)» ∧ garden) ∨ stipulation

theorem residual (g s : Prop) :
    (covered «rabban-shimon-b-gamliel-(ii)» g s ∧ ¬s) ↔ g ∧ ¬s := by
  simp [covered]
  grind

theorem same_outcome :
    covered «rabban-shimon-b-gamliel-(ii)» False True ∧
    covered «rabban-shimon-b-gamliel-(ii)» True False ∧
    ¬covered «rabban-shimon-b-gamliel-(ii)» False False := by
  simp [covered]

theorem remedy_difference (seed expenses : Nat) :
    (∀ threshold : Nat, threshold ≤ seed ↔ threshold ≤ expenses) ↔ seed = expenses := by
  constructor
  · intro h
    have a := h seed
    have b := h expenses
    omega
  · rintro rfl t
    rfl

end Talmud.SeedWarranty
