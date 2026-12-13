import VerifiedTalmud.Catalog

namespace Talmud.ScrollRadius
open Catalog

/- SOURCE: Eruvin 98a:4–5.
MODELING: Abaye contrasts distances strictly within and beyond four cubits. Leave the exact endpoint undecided. Use a positive scale per cubit. -/

def fits (p : Person) (scale d : Nat) (roll : Prop) := p=abaye ∧ (d<4*scale → roll) ∧ (4*scale<d → ¬roll)

theorem edge (s d : Nat) : fits abaye s d True ∧ fits abaye s d False ↔ d=4*s := by
  unfold fits at *
  grind

theorem failCase (s : Nat) (r : Prop) (h : s>0) : ¬(fits abaye s s r ∧ fits abaye s (5*s) r) := by
  unfold fits at *
  grind

end Talmud.ScrollRadius
