import VerifiedTalmud.Catalog

namespace Talmud.OverlappingTraits
open Catalog
set_option autoImplicit false

def traits (p : Person) (c h t : Prop) := p=«rav-yosef-b-chiyya» ∧ (c ∧ h ∧ t)

theorem partition (c h t : Prop) (x : traits «rav-yosef-b-chiyya» c h t) : ¬((c → ¬h) ∨ (h → ¬t) ∨ (c → ¬t)) := by
  unfold traits at *
  grind

theorem count (a b c : Nat) (h : traits «rav-yosef-b-chiyya» (a>0) (b>0) (c>0)) : 3≤a+b+c ∧ (a+b+c=3 ↔ a=b ∧ b=c ∧ c=1) := by
  unfold traits at *
  grind

end Talmud.OverlappingTraits
