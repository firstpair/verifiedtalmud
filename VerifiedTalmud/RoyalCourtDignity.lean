import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:1:2. One account infers unfitness of three from royal dignity already barring seven.
MODEL: Use a hypothetical minimum panel size for dignity. Do not assign the alternative explanations to particular speakers or infer a rule for the High Priest.
-/
namespace Talmud.RoyalCourtDignity
open Catalog

def test (d n : Nat) := d≤n

theorem criterion (d : Nat) (h : ¬test d 7) :
    ¬test d 3 ∧ (test d 23 ↔ 8≤d ∧ d≤23) := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    ¬test d 3 ∧ test d 7 ↔ 4≤d ∧ d≤7 := by
  simp [test] at * <;> grind

end Talmud.RoyalCourtDignity
