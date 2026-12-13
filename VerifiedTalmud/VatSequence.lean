import VerifiedTalmud.Catalog

namespace Talmud.VatSequence
open Catalog
set_option autoImplicit false

def allowed (p : Person) (f : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«hizkiyah-b-hiyya» ∧ ¬f

theorem contrast (f : Prop) : allowed «rabbi-yochanan-b-napacha» f ∧ ¬allowed «hizkiyah-b-hiyya» f ↔ f := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «hizkiyah-b-hiyya» := by decide
  unfold allowed at *
  grind

theorem reverse (f : Prop) (h : ¬allowed «hizkiyah-b-hiyya» f) : allowed «hizkiyah-b-hiyya» (¬f) ∧ allowed «rabbi-yochanan-b-napacha» (¬f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «hizkiyah-b-hiyya» := by decide
  unfold allowed at *
  grind

end Talmud.VatSequence
