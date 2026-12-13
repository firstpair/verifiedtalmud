import VerifiedTalmud.Catalog

namespace Talmud.JudicialPeace
open Catalog
set_option autoImplicit false

def peace (p : Person) (w l : Prop) := p=«shmuel-(amora)» ∧ (w ∧ l)

theorem loser (w l : Prop) (h : peace «shmuel-(amora)» w l) : ¬(l → ¬w) ∧ ¬(w → ¬l) := by
  unfold peace at *
  grind

theorem insufficient (w l : Prop) (h : w) : ¬peace «shmuel-(amora)» w l ↔ ¬l := by
  unfold peace at *
  grind

end Talmud.JudicialPeace
