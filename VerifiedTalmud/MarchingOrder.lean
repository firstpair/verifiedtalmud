import VerifiedTalmud.Catalog

namespace Talmud.MarchingOrder
open Catalog
set_option autoImplicit false

def reading (p : Person) (b c g : Prop) := p=«rabbi-oshaya» ∧ ((b → g) ∧ (¬b → c))

theorem column (b c g : Prop) (h : reading «rabbi-oshaya» b c g) (x : ¬g) : ¬b ∧ c := by
  unfold reading at *
  grind

theorem ambiguity (c g : Prop) : (reading «rabbi-oshaya» True c g ∧ reading «rabbi-oshaya» False c g) ↔ c ∧ g := by
  unfold reading at *
  grind

end Talmud.MarchingOrder
