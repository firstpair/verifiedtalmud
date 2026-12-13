import VerifiedTalmud.Catalog

namespace Talmud.EstateSecurity
open Catalog
set_option autoImplicit false

def covered (p : Person) (c o a : Nat) := p=«shimon-b-shetach» ∧ a≤c+o

theorem gain (c o a : Nat) : (covered «shimon-b-shetach» c o a ∧ ¬covered «shimon-b-shetach» c 0 a) ↔ c<a ∧ a≤c+o := by
  unfold covered at *
  grind

theorem separate (c o : Nat) : (covered «shimon-b-shetach» c o 100 ∧ ¬covered «shimon-b-shetach» c o 200) ↔ 100≤c+o ∧ c+o<200 := by
  unfold covered at *
  grind

end Talmud.EstateSecurity
