import VerifiedTalmud.Catalog

namespace Talmud.WrappedScroll
open Catalog
set_option autoImplicit false

def screened (p : Person) (w : Prop) (h : Nat) := p=«rabbi-abahu» ∧ (w ∨ 10≤h)

theorem cloth (h : Nat) : (screened «rabbi-abahu» True h ∧ ¬ screened «rabbi-abahu» False h) ↔ h<10 := by
  unfold screened at *
  grind

theorem raise (h k : Nat) (x : ¬ screened «rabbi-abahu» False h) : screened «rabbi-abahu» False (h+k) ↔ 10-h≤k := by
  unfold screened at *
  grind

end Talmud.WrappedScroll
