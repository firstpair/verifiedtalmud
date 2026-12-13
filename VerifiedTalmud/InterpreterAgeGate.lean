import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 14a:11. Rabbi Abbahu takes fifty as a minimum for a public interpreter. The alternate exposition concerns mastery of the five books.
MODEL: Compare only these criteria. Do not infer appointment from age or substitute one reading for the other.
-/
namespace Talmud.InterpreterAgeGate
open Catalog

def test (v : Person) (age books : Nat) (ageRule : Prop) := books≤5 ∧ v=«rabbi-abahu» ∧ (ageRule ∧ 50≤age ∨ ¬ageRule ∧ books=5)

theorem criterion (a b : Nat) :
    test «rabbi-abahu» a b False ∧ ¬test «rabbi-abahu» a b True ↔ b=5 ∧ a<50 := by
  simp [test] at * <;> grind

theorem boundary (a b t : Nat) (h : test «rabbi-abahu» a b False) :
    test «rabbi-abahu» (a+t) b True ↔ 50-a≤t := by
  simp [test] at * <;> grind

end Talmud.InterpreterAgeGate
