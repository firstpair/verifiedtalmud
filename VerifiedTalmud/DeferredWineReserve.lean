import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 28a:16-17. Rabbi Meir allows immediate use with later separation of two, ten and nine log, while three sages object.
MODEL: Compute only whether the enumerated reserve survives consumption under the permissive reading. No general tithe percentages or sufficiency for the opposing view are inferred.
-/
namespace Talmud.DeferredWineReserve
open Catalog

def test (v : Person) (n d : Nat) := v=«rabbi-meir» ∧ (d+2+10+9≤n)

theorem criterion (n d : Nat) (h : test «rabbi-meir» n d) :
    (test «rabbi-meir» n (d+1) ↔ 21<n-d) ∧ d≤n-21 := by
  simp [test] at * <;> grind

theorem boundary (d x : Nat) :
    test «rabbi-meir» 100 d ∧ ¬test «rabbi-meir» (100-x) d ↔ d≤79 ∧ 79<d+x := by
  simp [test] at * <;> grind

end Talmud.DeferredWineReserve
