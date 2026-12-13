import VerifiedTalmud.Catalog

namespace Talmud.AaronMemorial
open Catalog
set_option autoImplicit false

def account (p : Person) (h m w : Prop) := p=«aaron» ∧ (h ∧ (m ↔ w))

theorem compatibility (h m w : Prop) (x : account «aaron» h m w) (k : m) : h ∧ w := by
  unfold account at *
  grind

theorem literal (h w : Prop) (x : account «aaron» h True w) : ¬(h → ¬w) ∧ ¬(w → ¬h) := by
  unfold account at *
  grind

end Talmud.AaronMemorial
