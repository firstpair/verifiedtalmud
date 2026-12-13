import VerifiedTalmud.Catalog

namespace Talmud.HouseholdPortions
open Catalog
set_option autoImplicit false

def separate (p : Person) (w : Prop) (n : Nat) := p=«rabbi-yehudah-b-bava» ∧ ((w ∧ n=5) ∨ (¬w ∧ n=0))

theorem total (w : Prop) (a b : Nat) (x : separate «rabbi-yehudah-b-bava» w a) (y : separate «rabbi-yehudah-b-bava» (¬w) b) : a+b=5 ∧ (b<a ↔ w) := by
  unfold separate at *
  grind

theorem coverage (w : Prop) (a b k : Nat) (x : separate «rabbi-yehudah-b-bava» w a) (y : separate «rabbi-yehudah-b-bava» (¬w) b) (h : k≤5) : (a≤k ∧ b≤5-k) ↔ k=a := by
  unfold separate at *
  grind

end Talmud.HouseholdPortions
