import VerifiedTalmud.Catalog

namespace Talmud.UncertainBond
open Catalog
set_option autoImplicit false

/- Under Abaye's uncertainty, model possible obligation by OR
   and uncontested eligibility by AND across the two trigger rules. -/
def unresolved (p : Person) (death marriage : Prop) :=
  p = «abaye» ∧ (death ∨ marriage) ∧ ¬(death ∧ marriage)

theorem exact (d m : Prop) :
    unresolved «abaye» d m ↔ ¬(d ↔ m) := by
  unfold unresolved
  grind

theorem ambiguous (f : Prop → Prop) :
    ¬∀ d m, unresolved «abaye» d m → (d ↔ f True) := by
  intro h
  have a := h True False (by simp [unresolved])
  have b := h False True (by simp [unresolved])
  simp at a b
  exact b a

end Talmud.UncertainBond
