import VerifiedTalmud.Catalog

namespace Talmud.PearlPresumption
open Catalog
set_option autoImplicit false

def credit (p : Person) (c v x : Nat) (t : Prop) := p=«rav-ashi» ∧ ((t ∧ x=c+v) ∨ (¬t ∧ x=c))

theorem uncertain (c v x : Nat) (t : Prop) (h : credit «rav-ashi» c v x t) (b : 0<v) : (c<x ↔ t) ∧ c≤x ∧ x≤c+v := by
  unfold credit at *
  grind

theorem spread (c v x y : Nat) (a : credit «rav-ashi» c v x True) (b : credit «rav-ashi» c v y False) : x-y=v ∧ (x=y ↔ v=0) := by
  unfold credit at *
  grind

end Talmud.PearlPresumption
