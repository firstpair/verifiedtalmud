import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 59b:6-7. Rabbi Eliezer retains spinning even with a hundred maidservants.
MODEL: Count just the seven chores in the opening list. Assume the three successive exemptions are cumulative and leave the other six unchanged in the comparison with Rabbi Eliezer.
-/
namespace Talmud.SpinningReleaseScale
open Catalog

def test (v : Person) (n k : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (k=1+(if n<1 then 3 else 0)+(if n<2 then 2 else 0)+(if n<3 then 1 else 0))

theorem criterion (n k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n k) :
    (k=1 ↔ 3≤n) ∧ (k=2 ↔ n=2) := by
  simp [test] at * <;> grind

theorem boundary (m n k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n k) (r : test «rabbi-eliezer-b-hyrcanus» m k) (s : n<m) :
    3≤n ∧ k=1 := by
  simp [test] at * <;> grind

end Talmud.SpinningReleaseScale
