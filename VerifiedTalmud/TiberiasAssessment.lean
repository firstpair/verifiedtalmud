import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8a:10-11. Rabbi Yehuda HaNasi excludes scholars from the Tiberias tax as the number of other payers falls.
MODEL: Use the first halving of population and levy as exact integers. Model only that reduction and the exemption, without inferring the narrative’s general causal maxim.
-/
namespace Talmud.TiberiasAssessment
open Catalog

def test (v : Person) (n m t u s : Nat) := v=«rabi» ∧ (n=2*m ∧ t=2*u ∧ s=0)

theorem criterion (n m t u s : Nat) (h : test «rabi» n m t u s) :
    t-n=2*(u-m) ∧ s=0 := by
  simp [test] at * <;> grind

theorem boundary (n m t u s : Nat) (h : test «rabi» n m t u s) :
    (u=0 ↔ t=0) ∧ (0<t → s<u) := by
  simp [test] at * <;> grind

end Talmud.TiberiasAssessment
