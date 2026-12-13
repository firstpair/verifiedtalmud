import VerifiedTalmud.Catalog

namespace Talmud.ConsecutiveDeaths
open Catalog
set_option autoImplicit false

def distribution (k a b c : Nat) := ((k=1 ∨ k=3) ∧ a=k ∧ b=k ∧ c=k)

theorem balance (k a b c : Nat) (x : a+b+c=3*k) (y : k=1 ∨ k=3) : distribution k a b c ↔ k≤a ∧ k≤b ∧ k≤c := by
  unfold distribution at *
  grind

theorem concentrated (k a : Nat) (x : 0<k) (y : a=3*k) : ¬distribution k a 0 0 ∧ ¬distribution k 0 a 0 := by
  unfold distribution at *
  grind

end Talmud.ConsecutiveDeaths
