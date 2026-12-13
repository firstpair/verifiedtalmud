import VerifiedTalmud.Catalog

namespace Talmud.DoughEffort
open Catalog
set_option autoImplicit false

def effort (p : Person) (q n : Nat) (f : Prop) := p=«rav» ∧ (f ∧ n<q)

theorem festival (q n : Nat) (f : Prop) (x : effort «rav» q n f) : ∀ m : Nat, m ≤ n → effort «rav» q m True := by
  unfold effort at *
  grind

theorem increase (q n m : Nat) (x : effort «rav» q n True) (y : n≤m) : ¬effort «rav» q m True ↔ q-n≤m-n := by
  unfold effort at *
  grind

end Talmud.DoughEffort
