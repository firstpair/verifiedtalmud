import VerifiedTalmud.Catalog

namespace Talmud.MeritRecordShift
open Catalog
set_option autoImplicit false

def tilt (p : Person) (m s : Nat) := p=«rabbi-yose-b-chanina» ∧ (0<s ∧ s-1<m)

theorem swing (m s : Nat) (h : 0<s) : (tilt «rabbi-yose-b-chanina» m s ∧ m≤s) ↔ m=s := by
  unfold tilt at *
  grind

theorem deficit (m s : Nat) (h : m<s) : ¬(tilt «rabbi-yose-b-chanina» m s) ∧ (s-1=m ↔ s=m+1) := by
  unfold tilt at *
  grind

end Talmud.MeritRecordShift
