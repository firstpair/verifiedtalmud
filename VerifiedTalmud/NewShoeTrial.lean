import VerifiedTalmud.Catalog

namespace Talmud.NewShoeTrial
open Catalog
set_option autoImplicit false

def untested (p : Person) (a b : Nat) := p=«bar-kappara» ∧ (b≤a)

theorem prior (a b : Nat) (h : ¬untested «bar-kappara» a b) : a<b ∧ untested «bar-kappara» b a := by
  unfold untested at *
  grind

theorem delay (a b k : Nat) (x : ¬untested «bar-kappara» a b) : (untested «bar-kappara» (a+k) b ↔ b-a≤k) := by
  unfold untested at *
  grind

end Talmud.NewShoeTrial
