import VerifiedTalmud.Catalog

namespace Talmud.PriestlyTree
open Catalog
set_option autoImplicit false

def evidence (p : Person) (s t d : Prop) := p=«rav» ∧ s ∧ ¬t ∨ p=«shmuel-(amora)» ∧ (s ∧ ¬t ∨ d)

theorem separate (s t d : Prop) : evidence «shmuel-(amora)» s t d ∧ ¬evidence «rav» s t d ↔ d ∧ (¬s ∨ t) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold evidence at *
  grind

theorem agree (s t d : Prop) : (evidence «rav» s t d ↔ evidence «shmuel-(amora)» s t d) ↔ (d → s ∧ ¬t) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold evidence at *
  grind

end Talmud.PriestlyTree
