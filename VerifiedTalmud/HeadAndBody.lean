import VerifiedTalmud.Catalog

namespace Talmud.HeadAndBody
open Catalog
set_option autoImplicit false

def entry (p : Person) (b n : Nat) (h : Prop) := p=«rav-yosef-b-chiyya» ∧ (h ∧ b+b>n)

theorem boundary (b n : Nat) (h : Prop) (x : entry «rav-yosef-b-chiyya» b n h) (f : b≤n) : n-b<b ∧ ¬entry «rav-yosef-b-chiyya» (n-b) n h := by
  unfold entry at *
  grind

theorem threshold (b n : Nat) (h : Prop) (x : b+b=n) : ¬entry «rav-yosef-b-chiyya» b n h ∧ (entry «rav-yosef-b-chiyya» (b+1) n h ↔ h) := by
  unfold entry at *
  grind

end Talmud.HeadAndBody
