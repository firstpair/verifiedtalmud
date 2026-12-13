import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:2:1-2. Rabbi Meir’s reported penalty removes both detached and standing produce.
MODEL: Use disjoint quantities in the deliberate case only.
-/
namespace Talmud.PeahRemovalExtent
open Catalog

def test (v : Person) (d s n : Nat) := v=«rabbi-meir» ∧ (d+s=n)

theorem criterion (d s n : Nat) (h : test «rabbi-meir» d s n) :
    n-d=s ∧ (n=d ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (d s n k : Nat) (h : test «rabbi-meir» d s n) (q : k≤s) :
    test «rabbi-meir» (d+k) (s-k) n := by
  simp [test] at * <;> grind

end Talmud.PeahRemovalExtent
