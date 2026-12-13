import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 61a:21-22. Rabbi Akiva’s point of measurement is challenged with the distinction between inhabited and empty caves.
MODEL: Count distance from the eruv to the far edge and then outward, comparing the resident exception without assigning a radius to an empty cave.
-/
namespace Talmud.OccupiedCaveDistance
open Catalog

def test (v : Person) (e x : Nat) := v=«rabbi-akiva» ∧ (e+x≤2000)

theorem criterion (e x : Nat) :
    x≤2000 ∧ ¬test «rabbi-akiva» e x ↔ x≤2000 ∧ 2000-x<e := by
  simp [test] at * <;> grind

theorem boundary (e : Nat) :
    test «rabbi-akiva» e 0 ∧ ¬test «rabbi-akiva» e 1 ↔ e=2000 := by
  simp [test] at * <;> grind

end Talmud.OccupiedCaveDistance
