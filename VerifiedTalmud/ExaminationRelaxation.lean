import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 32a:16. Rabbi Ḥanina contrasts the Torah baseline with a relaxation in monetary cases for access to credit.
MODEL: Follow the initial two-class answer, before other qualifications. Count examinations required, not actual court practice.
-/
namespace Talmud.ExaminationRelaxation
open Catalog

def test (v : Person) (civil other required : Nat) (relaxed : Prop) := v=«rabbi-chanina-b-chama» ∧ ((relaxed ∧ required=other) ∨ (¬relaxed ∧ required=civil+other))

theorem reduction (c o a b : Nat) (h : test «rabbi-chanina-b-chama» c o a False) (k : test «rabbi-chanina-b-chama» c o b True) :
    a-b=c ∧ b≤a := by
  simp [test] at * <;> grind

theorem identify (c o a b : Nat) (h : test «rabbi-chanina-b-chama» c o a False) (k : test «rabbi-chanina-b-chama» c o b True) :
    a=b ↔ c=0 := by
  simp [test] at * <;> grind

end Talmud.ExaminationRelaxation
