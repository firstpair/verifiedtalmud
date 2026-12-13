import VerifiedTalmud.Catalog

namespace Talmud.TribalCharge
open Catalog
set_option autoImplicit false

def counts (p : Person) (b g : Nat) (i : Prop) := ((p=«rabbi-yehudah-b-ilai» ∧ b=12) ∨ (p=«shimon-bar-yochai» ∧ b=13)) ∧ (i → g=b) ∧ (¬i → g=0)

theorem difference (b g c d : Nat) (i : Prop) (h : counts «rabbi-yehudah-b-ilai» b g i) (j : counts «shimon-bar-yochai» c d i) : c+d=b+g+1 ∨ c+d=b+g+2 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold counts at *
  by_cases hi : i <;> grind

theorem identify (b g c d : Nat) (i : Prop) (h : counts «rabbi-yehudah-b-ilai» b g i) (j : counts «shimon-bar-yochai» c d i) : (c+d=b+g+2 ↔ i) ∧ (b+g<c+d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold counts at *
  by_cases hi : i <;> grind

end Talmud.TribalCharge
