import VerifiedTalmud.Catalog

namespace Talmud.AnointingContrast
open Catalog
set_option autoImplicit false

def contrast (p : Person) (l d : Prop) := p=«rebbi-simai» ∧ (l ∧ ¬d)

theorem exclude (l d : Prop) (h : ¬l) : ¬ contrast «rebbi-simai» l d ∧ ¬ contrast «rebbi-simai» l (¬d) := by
  unfold contrast at *
  grind

theorem unique (l d : Prop) (x : contrast «rebbi-simai» l d) : ¬ contrast «rebbi-simai» d l ∧ (l ↔ ¬d) := by
  unfold contrast at *
  grind

end Talmud.AnointingContrast
