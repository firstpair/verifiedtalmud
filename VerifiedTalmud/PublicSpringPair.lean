import VerifiedTalmud.Catalog

namespace Talmud.PublicSpringPair
open Catalog
set_option autoImplicit false

def qualify (p : Person) (u s : Prop) := p=«shmuel-(amora)» ∧ (u ∧ s)

theorem publicOnly (u s : Prop) : (qualify «shmuel-(amora)» u True ∧ ¬ qualify «shmuel-(amora)» u s) ↔ u ∧ ¬s := by
  unfold qualify at *
  grind

theorem springOnly (u s : Prop) : (qualify «shmuel-(amora)» True s ∧ ¬ qualify «shmuel-(amora)» u s) ↔ s ∧ ¬u := by
  unfold qualify at *
  grind

end Talmud.PublicSpringPair
