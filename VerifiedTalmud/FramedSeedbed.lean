import VerifiedTalmud.Catalog

namespace Talmud.FramedSeedbed
open Catalog
set_option autoImplicit false

def beds (p : Person) (f g n : Nat) := p=«rebbi-tanhum-from-bostra» ∧ (f=4+1 ∧ g=9 ∧ n=f+g)

theorem difference (f g n : Nat) (x : beds «rebbi-tanhum-from-bostra» f g n) : g-f=4 ∧ g<2*f := by
  unfold beds at *
  grind

theorem combine (f g n : Nat) (x : beds «rebbi-tanhum-from-bostra» f g n) : n=14 ∧ n-f=g := by
  unfold beds at *
  grind

end Talmud.FramedSeedbed
