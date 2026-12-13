import VerifiedTalmud.Catalog

namespace Talmud.VesselDurability
open Catalog
set_option autoImplicit false

def barrier (p : Person) (w b a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a ↔ ¬w ∨ ¬b))

theorem exception (w b a : Prop) (x : barrier «rabbi-yose-b-chalafta» w b a) : (¬a ↔ w ∧ b) ∧ (b → (a ↔ ¬w)) := by
  unfold barrier at *
  grind

theorem durability (w b a : Prop) (x : barrier «rabbi-yose-b-chalafta» w b a) : (barrier «rabbi-yose-b-chalafta» (¬w) b a ↔ ¬b) := by
  unfold barrier at *
  grind

end Talmud.VesselDurability
