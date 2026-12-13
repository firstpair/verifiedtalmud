import VerifiedTalmud.Catalog

namespace Talmud.VotingParity
open Catalog
set_option autoImplicit false

def margin (p : Person) (a b n : Nat) := p=«rabbi-abahu» ∧ (b=a+2 ∧ a+b=n)

theorem parity (a b n : Nat) (x : margin «rabbi-abahu» a b n) : n=2*(a+1) ∧ ¬margin «rabbi-abahu» a b 23 := by
  unfold margin at *
  grind

theorem large (a b : Nat) : (margin «rabbi-abahu» a b 70 ↔ a=34 ∧ b=36) ∧ ¬margin «rabbi-abahu» 11 12 23 := by
  unfold margin at *
  grind

end Talmud.VotingParity
