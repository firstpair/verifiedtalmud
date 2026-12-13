import VerifiedTalmud.Catalog

namespace Talmud.SoundAnalogy
open Catalog
set_option autoImplicit false

def allocation (p : Person) (t r s : Nat) := p=«rabbi-yonatan» ∧ (t=1 ∧ t+r=3 ∧ s=2*(t+r))

theorem total (t r s : Nat) (h : allocation «rabbi-yonatan» t r s) : t+r+s=9 ∧ r=2 := by
  unfold allocation at *
  grind

theorem reassign (t r s : Nat) (h : allocation «rabbi-yonatan» t r s) : 2*((t+1)+(r-1))=s ∧ t+1=r := by
  unfold allocation at *
  grind

end Talmud.SoundAnalogy
