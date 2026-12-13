import VerifiedTalmud.Catalog

namespace Talmud.FloatingSoil
open Catalog
set_option autoImplicit false

def liable (p : Person) (g r : Prop) := p=«rabbi-yirmeyah» ∧ (r → g)

theorem separate (g : Prop) : liable «rabbi-yirmeyah» g False ∧ ¬liable «rabbi-yirmeyah» g True ↔ ¬g := by
  unfold liable at *
  grind

theorem same (g r : Prop) : (liable «rabbi-yirmeyah» g r ↔ liable «rabbi-yirmeyah» g (¬r)) ↔ g := by
  unfold liable at *
  grind

end Talmud.FloatingSoil
