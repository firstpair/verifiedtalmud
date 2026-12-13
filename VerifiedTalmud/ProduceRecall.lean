import VerifiedTalmud.Catalog

namespace Talmud.ProduceRecall
open Catalog
set_option autoImplicit false

def returning (p : Person) (e a r : Prop) := p=«rabbi-nehemiyah» ∧ ((a → e) ∧ (a → r))

theorem block (e a r : Prop) (h : returning «rabbi-nehemiyah» e a r) (n : ¬r) : ¬a ∧ returning «rabbi-nehemiyah» True False r := by
  unfold returning at *
  grind

theorem boundary (e r : Prop) : (returning «rabbi-nehemiyah» e True r ↔ e) ↔ (e → r) := by
  unfold returning at *
  grind

end Talmud.ProduceRecall
