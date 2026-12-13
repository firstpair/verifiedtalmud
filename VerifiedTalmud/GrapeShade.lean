import VerifiedTalmud.Catalog

namespace Talmud.GrapeShade
open Catalog
set_option autoImplicit false

def narrow (p : Person) (g : Prop) := p=«rabbi-yose-b-chanina» ∧ (g)

theorem dispute (g l : Prop) : ((g ∨ l) ∧ ¬ narrow «rabbi-yose-b-chanina» g) ↔ l ∧ ¬g := by
  unfold narrow at *
  grind

theorem agreement (g l : Prop) : (narrow «rabbi-yose-b-chanina» g ↔ g ∨ l) ↔ (l → g) := by
  unfold narrow at *
  grind

end Talmud.GrapeShade
