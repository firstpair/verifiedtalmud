import VerifiedTalmud.Catalog

namespace Talmud.LossFrontier
open Catalog
set_option autoImplicit false

def loss (p : Person) (t l a : Nat) (r : Prop) := p=«rav-zera» ∧ (a≤t ∧ (r ∨ l≤t))

theorem contrast (t l a : Nat) : (loss «rav-zera» t l a True ∧ ¬loss «rav-zera» t l a False) ↔ a≤t ∧ t<l := by
  unfold loss at *
  grind

theorem distance (t l a k : Nat) (x : loss «rav-zera» t l a True) : (¬loss «rav-zera» t l a False ∧ loss «rav-zera» (t+k) l a False) ↔ t<l ∧ l-t≤k := by
  unfold loss at *
  grind

end Talmud.LossFrontier
