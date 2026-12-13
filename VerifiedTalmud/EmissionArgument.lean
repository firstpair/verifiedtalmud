import VerifiedTalmud.Catalog

namespace Talmud.EmissionArgument
open Catalog
set_option autoImplicit false

def inclusion (p : Person) (g f m : Prop) := p=«abaye» ∧ ((g → f) ∧ (f → m))

theorem first (g f m : Prop) (x : inclusion «abaye» g f m) (y : g) : m ∧ ¬(f → ¬m) := by
  unfold inclusion at *
  grind

theorem reverse (g f m : Prop) (x : inclusion «abaye» g f m) (y : ¬m) : ¬g ∧ ¬f := by
  unfold inclusion at *
  grind

end Talmud.EmissionArgument
