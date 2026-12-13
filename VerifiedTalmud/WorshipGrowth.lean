import VerifiedTalmud.Catalog

namespace Talmud.WorshipGrowth
open Catalog
set_option autoImplicit false

def growth (p : Person) (t w a : Prop) := p=«shmuel-(amora)» ∧ (a ∧ (t ∨ w))

theorem objection (t w : Prop) : (growth «shmuel-(amora)» t w True ∧ ¬t) ↔ w ∧ ¬t := by
  unfold growth at *
  grind

theorem convergence (t a : Prop) : (growth «shmuel-(amora)» t True a ↔ growth «shmuel-(amora)» t False a) ↔ t ∨ ¬a := by
  unfold growth at *
  grind

end Talmud.WorshipGrowth
