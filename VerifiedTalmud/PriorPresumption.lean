import VerifiedTalmud.Catalog

namespace Talmud.PriorPresumption
open Catalog
set_option autoImplicit false

def remaining (p : Person) (i t : Prop) := p=«shmuel-(amora)» ∧ (i ∧ ¬t)

theorem necessary (i t : Prop) (x : i) : (¬ remaining «shmuel-(amora)» i t ↔ t) ∧ remaining «shmuel-(amora)» i False := by
  unfold remaining at *
  grind

theorem limited (i t : Prop) (x : ¬ remaining «shmuel-(amora)» i t) (y : ¬t) : ¬i ∧ ¬ remaining «shmuel-(amora)» i True ∧ remaining «shmuel-(amora)» (¬i) t := by
  unfold remaining at *
  grind

end Talmud.PriorPresumption
