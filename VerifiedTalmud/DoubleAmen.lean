import VerifiedTalmud.Catalog

namespace Talmud.DoubleAmen
open Catalog
set_option autoImplicit false

def assent (p : Person) (a b : Nat) (u v : Prop) := p=«rabbi-meir» ∧ ((a≤b → u) ∧ (b<a → v))

theorem coverage (a b : Nat) (u v : Prop) (x : assent «rabbi-meir» a b u v) (y : assent «rabbi-meir» (b+1) b u v) (z : a≤b) : u ∧ v := by
  unfold assent at *
  grind

theorem future (a b : Nat) (u : Prop) (x : assent «rabbi-meir» a b u False) : a≤b ∧ u ∧ ¬assent «rabbi-meir» (b+1) b u False := by
  unfold assent at *
  grind

end Talmud.DoubleAmen
