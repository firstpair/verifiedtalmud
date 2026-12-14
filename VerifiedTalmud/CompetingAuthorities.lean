import VerifiedTalmud.Catalog

namespace Talmud.CompetingAuthorities
open Catalog
set_option autoImplicit false

def priority (p : Person) (m b r : Prop) := p=«shmuel-(amora)» ∧ ((m ∧ b → ¬r))

theorem exclude (m b r : Prop) (x : priority «shmuel-(amora)» m b r) (h : r) : ¬m ∨ ¬b := by
  unfold priority at *
  grind

theorem independence (m b : Prop) : (priority «shmuel-(amora)» m b True ∧ priority «shmuel-(amora)» m b False) ↔ ¬(m ∧ b) := by
  unfold priority at *
  grind

end Talmud.CompetingAuthorities
