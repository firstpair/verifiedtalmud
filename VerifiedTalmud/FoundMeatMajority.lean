import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 7:2:5. The paragraph opens with Crispus on strung meat and continues with two anonymous nine-to-one cases.
MODEL: Compare a known string marker with unmarked found meat under the majority rule. Treat the marker as independently decisive only where the opening permission applies.
-/
namespace Talmud.FoundMeatMajority
open Catalog

def test (v : Person) (marked : Prop) (proper other : Nat) := v=«rebbi-crispus» ∧ (marked ∨ other<proper)

theorem criterion (p o : Nat) :
    test «rebbi-crispus» True p o ∧ ¬test «rebbi-crispus» False p o ↔ p≤o := by
  simp [test] at * <;> grind

theorem boundary :
    test «rebbi-crispus» False 9 1 ∧ ¬test «rebbi-crispus» False 1 9 ∧ test «rebbi-crispus» True 1 9 := by
  simp [test] at * <;> grind

end Talmud.FoundMeatMajority
