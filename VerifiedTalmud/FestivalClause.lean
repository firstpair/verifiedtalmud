import VerifiedTalmud.Catalog

namespace Talmud.FestivalClause
open Catalog
set_option autoImplicit false

def reading (p : Person) (f w m : Prop) := p=«shmuel-(amora)» ∧ ((f ∧ (w ∨ m)) ∨ (¬f ∧ w ∧ m))

theorem distinguish (w m : Prop) : (reading «shmuel-(amora)» True w m ∧ ¬reading «shmuel-(amora)» False w m) ↔ (w ↔ ¬m) := by
  unfold reading at *
  grind

theorem agreement (w m : Prop) : (reading «shmuel-(amora)» True w m ↔ reading «shmuel-(amora)» False w m) ↔ (w ↔ m) := by
  unfold reading at *
  grind

end Talmud.FestivalClause
