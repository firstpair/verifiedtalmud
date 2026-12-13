import VerifiedTalmud.Catalog

namespace Talmud.ResidualWork
open Catalog
set_option autoImplicit false

def returning (p : Person) (y s i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (y ∨ ¬s ∨ i)

theorem extensionGap (s i : Prop) : (returning «rabbi-yochanan-b-napacha» True s i ∧ ¬returning «rabbi-yochanan-b-napacha» False s i) ↔ s ∧ ¬i := by
  unfold returning at *
  grind

theorem pause (y i : Prop) : (returning «rabbi-yochanan-b-napacha» y False i ∧ ¬returning «rabbi-yochanan-b-napacha» y True i) ↔ ¬y ∧ ¬i := by
  unfold returning at *
  grind

end Talmud.ResidualWork
