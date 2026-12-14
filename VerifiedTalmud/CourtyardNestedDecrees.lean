import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 85b:10-11. Abaye defends a Torah-law reading of Rabbi Shimon by objecting to a decree on a decree.
MODEL: Model the proposed protective extension as one additional level on a Torah base of zero or a rabbinic base of one. Assume the argument’s one-level ceiling.
-/
namespace Talmud.CourtyardNestedDecrees
open Catalog

def test (v w : Person) (b x : Nat) := v=«abaye» ∧ w=«shimon-bar-yochai» ∧ (b≤1 ∧ b+x≤1)

theorem criterion (b x : Nat) (q : test «abaye» «shimon-bar-yochai» b x) (k : 0<x) :
    b=0 ∧ x=1 := by
  simp [test,«abaye»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (b x : Nat) :
    test «abaye» «shimon-bar-yochai» b x ∧ ¬test «abaye» «shimon-bar-yochai» b (x+1) ↔ (b=1 ∧ x=0 ∨ b=0 ∧ x=1) := by
  simp [test,«abaye»,«shimon-bar-yochai»] at * <;> grind

end Talmud.CourtyardNestedDecrees
