import VerifiedTalmud.Catalog

namespace Talmud.OshayaGiftPair
open Catalog
set_option autoImplicit false

def paired (p : Person) (m w r : Nat) := p=«rabbi-oshaya» ∧ (0<r ∧ r≤m ∧ r≤w)

theorem bottleneck (m w r : Nat) (h : paired «rabbi-oshaya» m w r) : r+r≤m+w ∧ (r+r=m+w → m=w) := by
  unfold paired at *
  grind

theorem unbalanced (m w : Nat) (h : 0<m ∧ m<w) : paired «rabbi-oshaya» m w m ∧ ¬(paired «rabbi-oshaya» m w (m+1)) ∧ ¬(paired «rabbi-oshaya» m (w+1) (m+1)) := by
  unfold paired at *
  grind

end Talmud.OshayaGiftPair
