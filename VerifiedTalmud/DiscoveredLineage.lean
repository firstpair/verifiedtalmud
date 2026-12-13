import VerifiedTalmud.Catalog

namespace Talmud.DiscoveredLineage
open Catalog
set_option autoImplicit false

def service (p : Person) (d r v : Prop) := p=«rabbi-yannai» ∧ ((d ∨ r → v))

theorem challenge (d r v : Prop) (x : service «rabbi-yannai» d r v) (h : ¬v) : ¬d ∧ ¬r := by
  unfold service at *
  grind

theorem limits (d r : Prop) : (service «rabbi-yannai» d r True ∧ service «rabbi-yannai» d r False) ↔ ¬d ∧ ¬r := by
  unfold service at *
  grind

end Talmud.DiscoveredLineage
