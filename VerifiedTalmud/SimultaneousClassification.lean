import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 33a:4-5. Rabbi Hiyya and bar Kappara propose different counts under Rabbi Yose for simultaneous prohibitions.
MODEL: Assume the disputed pair and compare only the suggested simultaneous-onset reconstruction. Times denote when each prohibition first applies.
-/
namespace Talmud.SimultaneousClassification
open Catalog

def test (v : Person) (a b n : Nat) := a=b ∧ (v=«rabbi-chiyya» ∧ n=2 ∨ v=«bar-kappara» ∧ n=1)

theorem criterion (a b n m : Nat) (h : test «rabbi-chiyya» a b n) (k : test «bar-kappara» a b m) :
    n=2*m ∧ n-m=1 := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> grind

theorem boundary (a b n x : Nat) (h : test «rabbi-chiyya» a b n) :
    test «bar-kappara» a (b+x) 1 ↔ x=0 := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> grind

end Talmud.SimultaneousClassification
