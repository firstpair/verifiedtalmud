import VerifiedTalmud.Catalog

namespace Talmud.FutureAnalogue
open Catalog
set_option autoImplicit false

def past (p : Person) (a f : Prop) := p=«rav» ∧ a ∨ p=«shmuel-(amora)» ∧ a ∧ f

theorem split (a f : Prop) : (past «rav» a f ∧ ¬ past «shmuel-(amora)» a f) ↔ a ∧ ¬f := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold past at *
  grind

theorem equivalence (a f : Prop) : (past «rav» a f ↔ past «shmuel-(amora)» a f) ↔ (a → f) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold past at *
  grind

end Talmud.FutureAnalogue
