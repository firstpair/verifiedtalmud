import VerifiedTalmud.Catalog

namespace Talmud.WallResources
open Catalog
set_option autoImplicit false

def walls (p : Person) (u a r o : Prop) := p=«rav-huna» ∧ ((r ↔ u ∧ ¬a) ∧ (o ↔ u ∧ a))

theorem coverage (u a r o : Prop) (x : walls «rav-huna» u a r o) : (u ↔ r ∨ o) ∧ ¬(r ∧ o) := by
  unfold walls at *
  grind

theorem change (u a r o s t : Prop) (x : walls «rav-huna» u a r o) (y : walls «rav-huna» u (¬a) s t) : (r ↔ t) ∧ (s ↔ o) := by
  unfold walls at *
  grind

end Talmud.WallResources
