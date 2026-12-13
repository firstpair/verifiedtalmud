import VerifiedTalmud.Catalog

namespace Talmud.MovableMaintenance
open Catalog
set_option autoImplicit false

def fund (p : Person) (l m d : Nat) := p=«rav-huna» ∧ d≤l+m ∨ p=«shmuel-(amora)» ∧ d≤l

theorem gap (l m d : Nat) : (fund «rav-huna» l m d ∧ ¬fund «shmuel-(amora)» l m d) ↔ l<d ∧ d-l≤m := by
  have distinct : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold fund at *
  grind

theorem minimum (l m d : Nat) (h : fund «rav-huna» l m d) : fund «rav-huna» l (d-l) d ∧ d-l≤m ∧ (fund «shmuel-(amora)» l m d ↔ d-l=0) := by
  have distinct : «rav-huna» ≠ «shmuel-(amora)» := by decide
  unfold fund at *
  grind

end Talmud.MovableMaintenance
