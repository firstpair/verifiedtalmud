import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:8:4. Samuel contrasts the lender swearing and collecting with the borrower swearing before the pledge can be produced.
MODEL: Test the particular risk of later contradiction assuming one oath bearer, later production and a valuation conflict. Do not infer actual dishonesty.
-/
namespace Talmud.PledgeProductionRisk
open Catalog

def test (v : Person) (l b p c : Prop) := v=«shmuel-(amora)» ∧ (¬l ∧ b ∧ p ∧ c)

theorem criterion (l b p c : Prop) (h : l ↔ ¬b) (q : p ∧ c) :
    ¬test «shmuel-(amora)» l b p c ↔ l := by
  simp [test] at * <;> grind

theorem boundary (l b p c : Prop) (h : l ↔ ¬b) :
    (test «shmuel-(amora)» l b p c ↔ test «shmuel-(amora)» b l p c) ↔ ¬p ∨ ¬c := by
  simp [test] at * <;> grind

end Talmud.PledgeProductionRisk
