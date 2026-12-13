import VerifiedTalmud.Catalog

namespace Talmud.CommunalMusaf
open Catalog
set_option autoImplicit false

def reports (p : Person) (c i : Prop) := p=«rabbi-elazar-b-azaryah» ∧ ((i → c) ∧ (c → ¬i))

theorem combine (c i : Prop) (x : reports «rabbi-elazar-b-azaryah» c i) : ¬i ∧ ¬reports «rabbi-elazar-b-azaryah» (¬c) True := by
  unfold reports at *
  grind

theorem distinguish (c : Prop) : ((True → c) ↔ ¬(c → ¬True)) ∧ reports «rabbi-elazar-b-azaryah» c False := by
  unfold reports at *
  grind

end Talmud.CommunalMusaf
