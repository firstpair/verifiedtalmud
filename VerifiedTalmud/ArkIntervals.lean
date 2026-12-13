import VerifiedTalmud.Catalog

namespace Talmud.ArkIntervals
open Catalog

/- SOURCE: Sotah 35b:3–4.
MODELING: Compare the frequency of the two stated groups separately over completed steps. Count the first group as two and the second as fourteen. Adding them is an explicit cumulative reading, not a claim about the historical journey. -/

def groups (p : Person) (steps : Nat) :=
  if p = «rav-pappa-b-shmuel» then (steps,steps/6)
  else if p = «rav-chisda» then (steps/6,steps/36) else (0,0)
def total (p : Person) (n : Nat) :=
  2*(groups p n).1 + 14*(groups p n).2

theorem scaling (n : Nat) :
    groups «rav-chisda» (6*n) = groups «rav-pappa-b-shmuel» n := by
  have ne : «rav-chisda» ≠ «rav-pappa-b-shmuel» := by decide
  simp [groups,ne]
  <;> omega

theorem difference (n : Nat) :
    total «rav-chisda» n < total «rav-pappa-b-shmuel» n ↔ 0 < n := by
  have ne : «rav-chisda» ≠ «rav-pappa-b-shmuel» := by decide
  simp [total,groups,ne]
  <;> omega

theorem block (n : Nat) :
    total «rav-chisda» (n+36) = total «rav-chisda» n + 26 ∧
    total «rav-pappa-b-shmuel» (n+36) = total «rav-pappa-b-shmuel» n + 156 := by
  have ne : «rav-chisda» ≠ «rav-pappa-b-shmuel» := by decide
  simp [total,groups,ne]
  <;> omega

end Talmud.ArkIntervals
