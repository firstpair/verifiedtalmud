import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousVessels
open Catalog
set_option autoImplicit false

def use (p : Person) (u c v : Nat) := p=«king-solomon» ∧ (c=u ∧ v=u)

theorem no_prior (u c v : Nat) (x : use «king-solomon» u c v) : ¬(c<v) ∧ ¬(v<c) := by
  unfold use at *
  grind

theorem alternative (u c v t : Nat) (x : use «king-solomon» u c v) (h : t<u) : ¬ use «king-solomon» u t v ∧ t<c := by
  unfold use at *
  grind

end Talmud.SimultaneousVessels
