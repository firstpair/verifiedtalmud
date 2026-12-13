import VerifiedTalmud.Catalog

namespace Talmud.OilAndWineLink
open Catalog
set_option autoImplicit false

def parallel (p : Person) (o w u : Prop) := p=«rav-yosef-b-chiyya» ∧ (o ∧ (w ↔ u))

theorem connected (o w u : Prop) (x : parallel «rav-yosef-b-chiyya» o w u) (h : u) : w ∧ ¬(o ∧ ¬w) := by
  unfold parallel at *
  grind

theorem diagnosis (w u : Prop) : (parallel «rav-yosef-b-chiyya» True w u ∧ ¬parallel «rav-yosef-b-chiyya» True w (¬u)) ↔ (w ↔ u) := by
  unfold parallel at *
  grind

end Talmud.OilAndWineLink
