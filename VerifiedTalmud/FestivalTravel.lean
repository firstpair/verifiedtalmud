import VerifiedTalmud.Catalog

namespace Talmud.FestivalTravel
open Catalog
set_option autoImplicit false

def deal (p : Person) (j r : Prop) := p=«shmuel-(amora)» ∧ ((j ↔ ¬r))

theorem reversal (j r : Prop) : (deal «shmuel-(amora)» j r ↔ ¬deal «shmuel-(amora)» j (¬r)) ∧ (deal «shmuel-(amora)» j r ↔ ¬deal «shmuel-(amora)» (¬j) r) := by
  unfold deal at *
  grind

theorem paired (j r : Prop) : (deal «shmuel-(amora)» j r ↔ deal «shmuel-(amora)» (¬j) (¬r)) ∧ ¬(deal «shmuel-(amora)» j r ∧ deal «shmuel-(amora)» j (¬r)) := by
  unfold deal at *
  grind

end Talmud.FestivalTravel
