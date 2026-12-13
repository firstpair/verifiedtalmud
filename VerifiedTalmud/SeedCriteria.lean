import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 78a:20-21. Rabbi Yehuda reads seed as full descent, Rabbi Yose as conception within Israel.
MODEL: Restrict to children conceived within Israel with zero to two parents of Israelite descent. Test this criterion alone.
-/
namespace Talmud.SeedCriteria
open Catalog

def test (v : Person) (n : Nat) := n≤2 ∧ (v=«rabbi-yose-b-chalafta» ∨ (v=«rabbi-yehudah-b-ilai» ∧ n=2))

theorem contrast (n : Nat) :
    test «rabbi-yose-b-chalafta» n ∧ ¬test «rabbi-yehudah-b-ilai» n ↔ n=0 ∨ n=1 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem increment (n : Nat)  :
    test «rabbi-yehudah-b-ilai» (n+1) ↔ n=1 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.SeedCriteria
