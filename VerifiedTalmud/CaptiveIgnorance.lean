import VerifiedTalmud.Catalog

namespace Talmud.CaptiveIgnorance
open Catalog
set_option autoImplicit false

def included (p : Person) (k n c : Prop) := p=«rav» ∧ (¬n ∧ (k ∨ c))

theorem extension (k n c : Prop) : (included «rav» k n c ∧ ¬ included «rav» k n False) ↔ ¬n ∧ ¬k ∧ c := by
  unfold included at *
  grind

theorem equivalence (k n c : Prop) : (included «rav» k n c ↔ ¬n) ↔ n ∨ k ∨ c := by
  unfold included at *
  grind

end Talmud.CaptiveIgnorance
