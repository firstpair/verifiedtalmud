import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 106b:2. Rabbi Hanina offers two possible ages for Balaam and the reported register selects thirty-three.
MODEL: Use the two candidates as an explicit additional premise. Test the strict half-life inequality against a variable benchmark without deriving the candidates from the inequality.
-/
namespace Talmud.BalaamAgeInference
open Catalog

def test (v w : Person) (a n : Nat) := v=«rabbi-chanina-b-chama» ∧ w=«balaam» ∧ ((a=33 ∨ a=34) ∧ 2*a<n)

theorem criterion (n : Nat) :
    test «rabbi-chanina-b-chama» «balaam» 33 n ∧ ¬test «rabbi-chanina-b-chama» «balaam» 34 n ↔ n=67 ∨ n=68 := by
  simp [test,«rabbi-chanina-b-chama»,«balaam»] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbi-chanina-b-chama» «balaam» 33 n ∧ test «rabbi-chanina-b-chama» «balaam» 34 n ↔ 69≤n := by
  simp [test,«rabbi-chanina-b-chama»,«balaam»] at * <;> grind

end Talmud.BalaamAgeInference
