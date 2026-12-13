import VerifiedTalmud.Catalog

namespace Talmud.TreeShavings
open Catalog
set_option autoImplicit false

def permits (p : Person) (forTree shaving : Prop) :=
  (p = «rav» ∧ (shaving ∨ ¬forTree)) ∨ (p = «shmuel-(amora)» ∧ shaving ∧ ¬forTree)

theorem gap (t s : Prop) : (permits «rav» t s ∧ ¬permits «shmuel-(amora)» t s) ↔ (t ↔ s) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permits at *
  grind

theorem common (t s : Prop) : (permits «rav» t s ∧ permits «shmuel-(amora)» t s) ↔ ¬t ∧ s := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permits at *
  grind

end Talmud.TreeShavings
