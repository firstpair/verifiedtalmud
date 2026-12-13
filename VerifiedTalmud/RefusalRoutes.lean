import VerifiedTalmud.Catalog

namespace Talmud.RefusalRoutes
open Catalog
set_option autoImplicit false

def routes (p : Person) (a c m : Prop) := p=«shmuel-(amora)» ∧ a ∧ c ∨ p=«ulla» ∧ (a ∨ m)

theorem narrow (a c m : Prop) (h : routes «shmuel-(amora)» a c m) : routes «ulla» a c m ∧ ¬(¬a ∧ m) := by
  have distinct : «shmuel-(amora)» ≠ «ulla» := by decide
  unfold routes at *
  grind

theorem exceptional (a c m : Prop) : (routes «ulla» a c m ∧ ¬routes «shmuel-(amora)» a c m) ↔ (a ∧ ¬c) ∨ (¬a ∧ m) := by
  have distinct : «shmuel-(amora)» ≠ «ulla» := by decide
  unfold routes at *
  grind

end Talmud.RefusalRoutes
