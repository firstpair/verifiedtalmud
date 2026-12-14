import VerifiedTalmud.Catalog

namespace Talmud.HornAllocation
open Catalog

/- SOURCE: Sanhedrin 4a:7–10.
MODELING: Compare Huna’s explanation for Beit Shammai and Beit Hillel’s count, separating ideal allocations and indispensable uses. Do not identify either school with its founder. -/

def first (p : Person) (mentions : Nat) (ideal : Nat) (required : Nat) := p=«rav-huna» ∧ mentions=6 ∧ ideal=4 ∧ ideal+required=mentions

def second (mentions : Nat) (ideal : Nat) (required : Nat) := mentions=4 ∧ ideal=3 ∧ ideal+required=mentions

theorem discrepancy (mentions : Nat) (ideal : Nat) (required : Nat) : first «rav-huna» mentions ideal required → ∀ m i r : Nat, second m i r → mentions=m+2 ∧ required=r+1 := by
  unfold first second at *
  grind

theorem distinctivePerformance (mentions : Nat) (ideal : Nat) (required : Nat) : first «rav-huna» mentions ideal required → ∀ m i r n : Nat, second m i r → (r≤n ∧ n<required ↔ n=1) := by
  unfold first second at *
  grind

end Talmud.HornAllocation
