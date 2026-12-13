import VerifiedTalmud.Catalog

namespace Talmud.PublicCount
open Catalog

/- SOURCE: Gittin 46a:8–9.
MODELING: Minimum attendance for a public vow, with the interpretation of the public as a congregation ascribed to the unqualified Rabbi Yitzhak here. No decision on dissolution. -/

def many (p : Person) (n : Nat) :=
 (p=«rav-nachman-b-yaakov» ∧ (3≤n)) ∨ (p=«rabbi-yitzhak» ∧ (10≤n))

theorem contrast (n : Nat) : many «rav-nachman-b-yaakov» n ∧ ¬many «rabbi-yitzhak» n ↔ 3≤n ∧ n≤9 := by
  have ne : «rav-nachman-b-yaakov» ≠ «rabbi-yitzhak» := by decide
  unfold many; grind

theorem intersection (n : Nat) : many «rav-nachman-b-yaakov» n ↔ many «rabbi-yitzhak» (n+7) := by
  have ne : «rav-nachman-b-yaakov» ≠ «rabbi-yitzhak» := by decide
  unfold many; grind

end Talmud.PublicCount
