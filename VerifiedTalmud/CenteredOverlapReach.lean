import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 45a:1-2. Rabbi Eliezer’s two-versus-three ruling is tested against centered four-cubit placement.
MODEL: Use the suggested symmetric allocation with boundary contact sufficient in this reading. Model only that proposed inference.
-/
namespace Talmud.CenteredOverlapReach
open Catalog

def test (v : Person) (d s : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (2*s=4 ∧ d≤s)

theorem criterion (d s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» d s ↔ s=2 ∧ d≤2 := by
  simp [test] at * <;> grind

theorem boundary (d s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» d s ∧ ¬test «rabbi-eliezer-b-hyrcanus» (d+1) s ↔ d=2 ∧ s=2 := by
  simp [test] at * <;> grind

end Talmud.CenteredOverlapReach
