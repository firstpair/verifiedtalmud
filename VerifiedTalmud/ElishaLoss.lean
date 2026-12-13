import VerifiedTalmud.Catalog

namespace Talmud.ElishaLoss
open Catalog
set_option autoImplicit false

def analogy (p : Person) (d a n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → n) ∧ (a → n))

theorem shared (d a n : Prop) (h : analogy «rabbi-yochanan-b-napacha» d a n) : (d ∨ a → n) ∧ (¬n → ¬d ∧ ¬a) := by
  unfold analogy at *
  grind

theorem distinct : analogy «rabbi-yochanan-b-napacha» True False True ∧ analogy «rabbi-yochanan-b-napacha» False True True ∧ ¬analogy «rabbi-yochanan-b-napacha» False True False := by
  unfold analogy at *
  grind

end Talmud.ElishaLoss
