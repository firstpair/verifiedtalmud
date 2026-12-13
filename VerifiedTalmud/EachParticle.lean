import VerifiedTalmud.Catalog

namespace Talmud.EachParticle
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b c d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (b<a ∧ d<c)

theorem whole (a b c d : Nat) (h : majority «rabbi-yochanan-b-napacha» a b c d) : b+d<a+c ∧ b+d+2≤a+c := by
  unfold majority at *
  grind

theorem converse (n : Nat) (_h : n>0) : 0+n<(n+1)+0 ∧ ¬majority «rabbi-yochanan-b-napacha» (n+1) 0 0 n := by
  unfold majority at *
  grind

end Talmud.EachParticle
