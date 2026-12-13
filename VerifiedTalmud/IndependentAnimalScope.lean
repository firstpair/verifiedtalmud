import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 74a:16-17. Rabbi Meir and the Sages differ on the live nine-month case following the maternal rite.
MODEL: Track whether an additional rite is necessary among the specified eight- and nine-month cases only. Hold the mother’s rite valid.
-/
namespace Talmud.IndependentAnimalScope
open Catalog

def test (v : Person) (b : Prop) (n t : Nat) := v=«rabbi-meir» ∧ (b ∧ n=9 ∧ t=1)

theorem criterion (n t : Nat) :
    test «rabbi-meir» True n t ∧ ¬test «rabbi-meir» False n t ↔ n=9 ∧ t=1 := by
  simp [test] at * <;> omega

theorem boundary (n t : Nat) (q : test «rabbi-meir» True n t) :
    ¬test «rabbi-meir» True (n-1) t ∧ ¬test «rabbi-meir» True n (t-1) := by
  simp [test] at * <;> omega

end Talmud.IndependentAnimalScope
