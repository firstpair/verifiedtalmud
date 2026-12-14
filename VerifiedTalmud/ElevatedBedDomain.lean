import VerifiedTalmud.Catalog

namespace Talmud.ElevatedBedDomain
open Catalog
set_option autoImplicit false

def explanation (p : Person) (o h c v g : Prop) := p=«rava» ∧ ((g ↔ o ∧ ((h ∧ ¬c) ∨ v)))

theorem independent (o h c v g : Prop) (k : explanation «rava» o h c v g) (l : h) (m : ¬c) : (g ↔ o) := by
  unfold explanation at *
  grind

theorem necessity (o h c v g : Prop) (k : explanation «rava» o h c v g) (l : g) (m : ¬v) : o ∧ h ∧ ¬c := by
  unfold explanation at *
  grind

end Talmud.ElevatedBedDomain
