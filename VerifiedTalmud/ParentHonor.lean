import VerifiedTalmud.Catalog

namespace Talmud.ParentHonor
open Catalog
set_option autoImplicit false

def honor (p : Person) (o g d : Prop) := p=«rabbi-yirmeyah» ∧ (o ∧ ¬g ∧ (d → (o → g)))

theorem objection (o g d : Prop) (h : honor «rabbi-yirmeyah» o g d) : ¬d ∧ ¬(o → g) := by
  unfold honor at *
  grind

theorem weaker (o g : Prop) : honor «rabbi-yirmeyah» o g False ↔ o ∧ ¬g := by
  unfold honor at *
  grind

end Talmud.ParentHonor
