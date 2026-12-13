import VerifiedTalmud.Catalog

namespace Talmud.EighthNight
open Catalog
set_option autoImplicit false

def before (p : Person) (d : Nat) := p=«rabbi-tanchum-b-chiya» ∧ (1≤d ∧ d<8)

theorem last (d : Nat) (x : before «rabbi-tanchum-b-chiya» d) : ¬before «rabbi-tanchum-b-chiya» (d+1) ↔ d=7 := by
  unfold before at *
  grind

theorem remaining (d k : Nat) (x : before «rabbi-tanchum-b-chiya» d) : before «rabbi-tanchum-b-chiya» (d+k) ↔ k≤7-d := by
  unfold before at *
  grind

end Talmud.EighthNight
