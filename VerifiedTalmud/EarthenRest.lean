import VerifiedTalmud.Catalog

namespace Talmud.EarthenRest
open Catalog
set_option autoImplicit false

def condition (p : Person) (m i : Prop) := p=«hizkiyah-b-hiyya» ∧ m → i

theorem exclude (m i : Prop) (h : condition «hizkiyah-b-hiyya» m i) (x : ¬i) : ¬m ∧ ¬condition «hizkiyah-b-hiyya» True i := by
  unfold condition at *
  grind

theorem converse (i : Prop) : condition «hizkiyah-b-hiyya» True i ∧ condition «hizkiyah-b-hiyya» False i ↔ i := by
  unfold condition at *
  grind

end Talmud.EarthenRest
