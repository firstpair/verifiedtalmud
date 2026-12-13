import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 9a:17-18. Rabbi Akiva’s reading of that night blocks an analogy offering a further night and intervening day.
MODEL: Index consecutive periods from the first night by zero, one and two and compare the proposed three periods to the single-night reading.
-/
namespace Talmud.SecondNightExclusion
open Catalog

def test (v : Person) (i : Nat) := v=«rabbi-akiva» ∧ (i=0)

theorem criterion (i : Nat) :
    i≤2 ∧ ¬test «rabbi-akiva» i ↔ i=1 ∨ i=2 := by
  simp [test] at * <;> grind

theorem boundary (i j : Nat) (h : i<j) (q : j≤2) (k : ¬test «rabbi-akiva» i) :
    i=1 ∧ j=2 ∧ ¬test «rabbi-akiva» j := by
  simp [test] at * <;> grind

end Talmud.SecondNightExclusion
