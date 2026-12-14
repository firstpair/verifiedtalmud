import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 64b:21-22. Rabbi Yishmael objects to extending Rabbi Akiva’s two-world assignment by a third distinct world.
MODEL: Compare just the two highlighted forms with all three expressions. Partition occurrences into distinct world references and ordinary verbal repetitions.
-/
namespace Talmud.ThirdWorldRedundancy
open Catalog

def test (v : Person) (d r : Nat) := d≤2 ∧ (v=«rabbi-yishmael-b-elisha» ∧ d+r=2 ∨ v=«rabbi-akiva» ∧ d+r=3)

theorem criterion (d r : Nat) :
    test «rabbi-yishmael-b-elisha» d r ↔ test «rabbi-akiva» d (r+1) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (d r : Nat) (q : test «rabbi-akiva» d r) :
    1≤r ∧ (r=1 ↔ d=2) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.ThirdWorldRedundancy
