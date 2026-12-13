import VerifiedTalmud.Catalog

namespace Talmud.CityRemainder
open Catalog
set_option autoImplicit false

def reserve (p : Person) (r c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 50≤r ∨ p=«shimon-bar-yochai» ∧ 3≤c

theorem small (r c : Nat) : (reserve «shimon-bar-yochai» r c ∧ ¬reserve «rabbi-yehudah-b-ilai» r c) ↔ 3≤c ∧ r<50 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold reserve at *
  grind

theorem density (c : Nat) : (reserve «shimon-bar-yochai» (2*c) c ∧ ¬reserve «rabbi-yehudah-b-ilai» (2*c) c) ↔ 3≤c ∧ c≤24 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold reserve at *
  grind

end Talmud.CityRemainder
