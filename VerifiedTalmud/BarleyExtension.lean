import VerifiedTalmud.Catalog

namespace Talmud.BarleyExtension
open Catalog
set_option autoImplicit false

def apply (p : Person) (m w b d : Prop) := p=«hizkiyah-b-hiyya» ∧ ((¬m → b) ∧ (¬w → d))

theorem barley (m w b d : Prop) (h : apply «hizkiyah-b-hiyya» m w b d) (x : ¬m ∧ ¬w) : b ∧ d := by
  unfold apply at *
  grind

theorem separate (m w b d : Prop) (h : apply «hizkiyah-b-hiyya» m w b d) (x : ¬b ∨ ¬d) : m ∨ w := by
  unfold apply at *
  grind

end Talmud.BarleyExtension
