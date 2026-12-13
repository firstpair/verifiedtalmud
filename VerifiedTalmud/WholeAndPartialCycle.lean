import VerifiedTalmud.Catalog
/-! 9b:2. The two reports count different parts of one interval. These are textual conventions. -/
namespace Talmud.WholeAndPartialCycle
open Catalog

def count (p : Person) := if p = «rabbi-shimon-b-lakish» then 30 else if p = «rav-chisda» then 20 else 0
theorem omitted (k : Nat) : count «rabbi-shimon-b-lakish» = count «rav-chisda» + k ↔ k = 10 := by
  have h : «rav-chisda» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [count,h]; omega
theorem scaled (k : Nat) : k * count «rabbi-shimon-b-lakish» = k * count «rav-chisda» + k * (7+3) := by
  rw [(omitted _).mpr rfl,Nat.mul_add]

end Talmud.WholeAndPartialCycle
