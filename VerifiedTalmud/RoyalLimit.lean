import VerifiedTalmud.Catalog

/-! Jerusalem Sanhedrin 2:6:1–3 and Sanhedrin 21a:3–8.
Test a proposed household against the two express readings of the verse.
The first, anonymous clause contributes the number alone. It is not
taken to permit every household below the ceiling on other grounds. -/
namespace Talmud.RoyalLimit
open Catalog

def permits (judge : Person) (turns : Person → Prop) (family : List Person) :=
  (judge = «rabbi-yehudah-b-ilai» ∨
    judge = «shimon-bar-yochai» ∧ family.length ≤ 18) ∧
  ∀ p, p ∈ family → ¬turns p

theorem separation (turns : Person → Prop) (f : List Person) :
    (permits «rabbi-yehudah-b-ilai» turns f ∧ ¬permits «shimon-bar-yochai» turns f) ↔
      18 < f.length ∧ ∀ p, p ∈ f → ¬turns p := by
  have d : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [permits,d]
  grind

theorem first_refusal (turns : Person → Prop) (p : Person) :
    (¬permits «shimon-bar-yochai» turns [p] ∧
      ¬permits «rabbi-yehudah-b-ilai» turns [p]) ↔ turns p := by
  simp [permits]

/-- Members bear a resemblance to Abigail in this respect only.
No repetition of one woman is required. -/
theorem abigail_case (turns : Person → Prop) (f : List Person)
    (model : ¬turns abigail) (like : ∀ p, p ∈ f → (turns p ↔ turns abigail)) :
    (permits «rabbi-yehudah-b-ilai» turns f ∧ ¬permits «shimon-bar-yochai» turns f) ↔
      18 < f.length := by
  rw [separation]
  exact ⟨And.left, fun h => ⟨h, fun p hp t => model ((like p hp).mp t)⟩⟩

theorem last_addition (turns : Person → Prop) (p : Person) (f : List Person)
    (safe : permits «shimon-bar-yochai» turns f) :
    permits «shimon-bar-yochai» turns (p :: f) ↔ ¬turns p ∧ f.length < 18 := by
  have d : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [permits,d] at *
  grind

theorem both_clauses (turns : Person → Prop) (f : List Person) :
    permits «shimon-bar-yochai» turns f ↔
      f.length ≤ 18 ∧ permits «rabbi-yehudah-b-ilai» turns f := by
  have d : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [permits,d]

/-- Treasuries under two possible payroll horizons. Treat the two
annual needs as additive and assume no competing expenses. -/
def annual (judge : Person) (holdings year : Nat) :=
  judge = «rabbi-yehoshua-b-levi» ∧ holdings ≤ year

theorem next_year (now future : Nat) :
    (∃ h, h ≤ now + future ∧ ¬annual «rabbi-yehoshua-b-levi» h now) ↔ 0 < future := by
  simp [annual]
  constructor
  · rintro ⟨h,a,b⟩
    omega
  · intro h
    exact ⟨now + future, Nat.le_refl _, by omega⟩

theorem full_payroll (h now : Nat) (enough : now ≤ h) :
    annual «rabbi-yehoshua-b-levi» h now ↔ h = now := by
  simp [annual]
  omega

end Talmud.RoyalLimit
