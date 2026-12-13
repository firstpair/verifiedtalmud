import VerifiedTalmud.Catalog

namespace Talmud.SmoothedFruit
open Catalog
set_option autoImplicit false

def dues (p : Person) (s t f : Prop) := p=«rabbi-haggai» ∧ ((t ↔ s) ∧ (s → ¬f))

theorem after (s t f : Prop) (x : dues «rabbi-haggai» s t f) (q : t) : s ∧ ¬f ∧ ¬(t → f) := by
  unfold dues at *
  grind

theorem before (s t : Prop) : (dues «rabbi-haggai» s t True ∧ dues «rabbi-haggai» s t False) ↔ ¬s ∧ ¬t := by
  unfold dues at *
  grind

end Talmud.SmoothedFruit
