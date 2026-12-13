import VerifiedTalmud.Catalog

namespace Talmud.StoredShroud
open Catalog
set_option autoImplicit false

def fringes (p : Person) (w c s : Prop) := p=«shmuel-(amora)» ∧ (w ∧ (c ∨ s))

theorem storage (w c : Prop) : (fringes «shmuel-(amora)» w c True ∧ ¬fringes «shmuel-(amora)» w c False) ↔ w ∧ ¬c := by
  unfold fringes at *
  grind

theorem evidence (c w : Prop) (x : fringes «shmuel-(amora)» w c False) : fringes «shmuel-(amora)» w False True ∧ ¬fringes «shmuel-(amora)» False c True := by
  unfold fringes at *
  grind

end Talmud.StoredShroud
