import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 19a:13. The reported minimum of ten consolers excludes mourners under either arrangement.
MODEL: Count all participants and the subset mourning independently of who moves.
-/
namespace Talmud.ConsolationLineExclusions
open Catalog

def test (n m : Nat) := 10≤n-m

theorem criterion (n m k : Nat) :
    test (n+k) (m+k) ↔ test n m := by
  simp [test] at * <;> grind

theorem boundary (n m k : Nat) (h : m≤n) :
    test (n+k) m ↔ 10-(n-m)≤k := by
  simp [test] at * <;> grind

end Talmud.ConsolationLineExclusions
