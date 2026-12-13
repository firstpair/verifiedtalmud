import VerifiedTalmud.Catalog

namespace Talmud.MorningDeed
open Catalog
set_option autoImplicit false

def survives (p authority : Person) (onRecovery superseded : Prop) :=
  p = «rav-tovi-b-matana» ∧ authority = «shmuel-(amora)» ∧ ¬(onRecovery ∧ superseded)

theorem needed (r : Prop) :
    ¬survives «rav-tovi-b-matana» «shmuel-(amora)» r True ↔ r := by
  simp [survives]

theorem timing_insufficient (s : Prop) :
    (∀ r, survives «rav-tovi-b-matana» «shmuel-(amora)» r s) ↔ ¬s := by
  constructor
  · intro h
    have a := h True
    unfold survives at a
    grind
  · unfold survives
    grind

end Talmud.MorningDeed
