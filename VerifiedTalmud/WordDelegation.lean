import VerifiedTalmud.Catalog

namespace Talmud.WordDelegation
open Catalog
set_option autoImplicit false

def directives (p : Person) (d : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬d ∨ p=«rabbi-meir» ∧ d

theorem choice (d : Prop) (_h : directives «rabbi-yose-b-chalafta» d ∨ directives «rabbi-meir» d) : (directives «rabbi-meir» d ↔ ¬directives «rabbi-yose-b-chalafta» d) ∧ (directives «rabbi-yose-b-chalafta» d ↔ ¬d) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold directives at *
  grind

theorem population (d : Prop) (k : directives «rabbi-yose-b-chalafta» d) : ¬directives «rabbi-meir» d ∧ directives «rabbi-meir» (¬d) ∧ ¬directives «rabbi-yose-b-chalafta» (¬d) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold directives at *
  grind

end Talmud.WordDelegation
