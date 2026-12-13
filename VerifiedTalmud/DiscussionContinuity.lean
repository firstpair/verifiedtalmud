import VerifiedTalmud.Catalog

namespace Talmud.DiscussionContinuity
open Catalog
set_option autoImplicit false

def context (p : Person) (s r : Prop) := p=«shmuel-(amora)» ∧ s ∨ p=«abaye» ∧ (s ∨ r)

theorem gap (s r : Prop) : (context «abaye» s r ∧ ¬context «shmuel-(amora)» s r) ↔ r ∧ ¬s := by
  have distinct : «shmuel-(amora)» ≠ «abaye» := by decide
  unfold context at *
  grind

theorem limit (s r : Prop) (h : ¬r) : (context «abaye» s r ↔ context «shmuel-(amora)» s r) ∧ (¬context «abaye» s r ↔ ¬s) := by
  have distinct : «shmuel-(amora)» ≠ «abaye» := by decide
  unfold context at *
  grind

end Talmud.DiscussionContinuity
