import VerifiedTalmud.Catalog

namespace Talmud.IdolAttributes
open Catalog
set_option autoImplicit false

def attributes (r b g : Prop) := (r ∨ b ∨ g)

theorem withoutRod (b g : Prop) : (attributes False b g ∧ ¬ attributes False False g) ↔ b ∧ ¬g := by
  unfold attributes at *
  grind

theorem substitute (r b g : Prop) : (¬ attributes r b g ↔ ¬ attributes False b g ∧ ¬ attributes r False g) ∧ (attributes True b g ↔ attributes r True g) := by
  unfold attributes at *
  grind

end Talmud.IdolAttributes
