import VerifiedTalmud.Catalog

namespace Talmud.FestivalCrowd
open Catalog
set_option autoImplicit false

def gates (p : Person) (m r : Prop) := p=«abaye» ∧ ¬m ∧ r ∨ p=«rava» ∧ m ∧ ¬r

theorem choice (m r : Prop) (x : gates «abaye» m r ∨ gates «rava» m r) : (m ↔ ¬r) ∧ (m ↔ gates «rava» m r) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold gates at *
  grind

theorem outside (m r : Prop) : (¬gates «abaye» m r ∧ ¬gates «rava» m r) ↔ (m ↔ r) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold gates at *
  grind

end Talmud.FestivalCrowd
