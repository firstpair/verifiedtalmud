import VerifiedTalmud.Catalog

namespace Talmud.AdarRepeat
open Catalog
set_option autoImplicit false

def adar (p : Person) (f t v c : Prop) := p=«rabbi-chiyya» ∧ ((f ∨ t → v) ∧ (c ↔ f ∧ t))

theorem joint (f t v c : Prop) (x : adar «rabbi-chiyya» f t v c) (h : ¬c ∧ f) : v ∧ ¬t := by
  unfold adar at *
  grind

theorem custom (v : Prop) : (adar «rabbi-chiyya» True True v True ∧ adar «rabbi-chiyya» True False v False) ↔ v := by
  unfold adar at *
  grind

end Talmud.AdarRepeat
