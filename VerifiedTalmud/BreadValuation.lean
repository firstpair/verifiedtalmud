import VerifiedTalmud.Catalog

namespace Talmud.BreadValuation
open Catalog
set_option autoImplicit false

/- Compare a loaf returned in kind with fixing the initial money value. -/
def exposure (p : Person) (old now : Nat) (fixed : Bool) :=
  if p = «hillel» then (if fixed then old else now) - old else 0

theorem uniform (old : Nat) (f : Bool) :
    (∀ t, exposure «hillel» old t f = 0) ↔ f = true := by
  constructor
  · intro h
    have a := h (old+1)
    cases f <;> simp [exposure] at *
  · rintro rfl t
    simp [exposure]

theorem single_market (old now : Nat) :
    exposure «hillel» old now false = exposure «hillel» old now true ↔ now ≤ old := by
  simp [exposure]
  omega

end Talmud.BreadValuation
