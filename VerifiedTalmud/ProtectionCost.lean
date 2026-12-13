import VerifiedTalmud.Catalog

namespace Talmud.ProtectionCost
open Catalog
set_option autoImplicit false

def supports (p : Person) (innerBuilt acceptsCost : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ (innerBuilt → acceptsCost)

theorem nonTransfer : ∃ c : Prop, supports «rabbi-yose-b-chalafta» False c ∧ ¬c := by
  exact ⟨False,by simp [supports]⟩

theorem uncertain (i : Prop) :
    (supports «rabbi-yose-b-chalafta» i True ∧ supports «rabbi-yose-b-chalafta» i False) ↔ ¬i := by
  unfold supports at *
  grind

end Talmud.ProtectionCost
