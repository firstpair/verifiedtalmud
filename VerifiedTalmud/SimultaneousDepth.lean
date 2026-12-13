import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousDepth
open Catalog
set_option autoImplicit false

def completion (p : Person) (d k : Nat) (s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ d<10 ∧ d+k=10 ∧ s

theorem remaining (d k : Nat) (s : Prop) (h : completion «rabbi-yochanan-b-napacha» d k s) : k=10-d ∧ k>0 := by
  unfold completion at *
  grind

theorem uniqueDepth (d e k : Nat) (s : Prop) (h : completion «rabbi-yochanan-b-napacha» d k s) (j : completion «rabbi-yochanan-b-napacha» e k True) : d=e ∧ s := by
  unfold completion at *
  grind

end Talmud.SimultaneousDepth
