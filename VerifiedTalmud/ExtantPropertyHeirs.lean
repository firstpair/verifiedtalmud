import VerifiedTalmud.Catalog

namespace Talmud.ExtantPropertyHeirs
open Catalog
set_option autoImplicit false

def recovery (p : Person) (i l r : Prop) := p=«rabbi-oshaya» ∧ ((r ↔ i ∨ l))

theorem division (i l r : Prop) (h : recovery «rabbi-oshaya» i l r) : (r ∧ ¬i ↔ l ∧ ¬i) ∧ (¬r → ¬l) := by
  unfold recovery at *
  grind

theorem disappearance (l a b : Prop) (h : recovery «rabbi-oshaya» True l a) (k : recovery «rabbi-oshaya» False l b) : (a≠b ↔ ¬l) := by
  unfold recovery at *
  grind

end Talmud.ExtantPropertyHeirs
