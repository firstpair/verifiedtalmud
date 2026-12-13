import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:2. Rabbi Meir generalizes suspicion where the sages confine it to the suspect matter.
MODEL: For a person who undertook fellowship, index matters by natural numbers and compare the two rules for a single report.
-/
namespace Talmud.SpecificSuspicionScope
open Catalog

def test (v : Person) (r : Prop) (x y : Nat) := v=«rabbi-meir» ∧ (r ∨ x=y)

theorem criterion (x y z : Nat) (q : x≠y) (h : test «rabbi-meir» False x z) :
    ¬test «rabbi-meir» False y z ∧ test «rabbi-meir» True y z := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rabbi-meir» True x (y+1) ∧ ¬test «rabbi-meir» False y (y+1) := by
  simp [test] at * <;> grind

end Talmud.SpecificSuspicionScope
