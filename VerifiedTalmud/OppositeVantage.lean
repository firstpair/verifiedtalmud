import VerifiedTalmud.Catalog

namespace Talmud.OppositeVantage
open Catalog
set_option autoImplicit false

def appears (p : Person) (s g : Prop) := p=«moses» ∧ (g ↔ ¬s)

theorem observer (s t g h : Prop) (x : appears «moses» s g) (y : appears «moses» t h) : ((g ↔ h) ↔ (s ↔ t)) ∧ ¬(s ↔ g) := by
  unfold appears at *
  grind

theorem search (s g h : Prop) (x : appears «moses» s g) (y : appears «moses» g h) : (h ↔ s) ∧ ¬(h ↔ g) := by
  unfold appears at *
  grind

end Talmud.OppositeVantage
