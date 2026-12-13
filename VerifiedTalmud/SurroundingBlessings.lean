import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 20b:16. Rabbi Yehuda includes blessings before and after where the anonymous ruling retains only the blessing following food.
MODEL: Count positions, not the number of benedictions at a position, for Shema and meals under the stated condition.
-/
namespace Talmud.SurroundingBlessings
open Catalog

def test (v : Person) (shema meals : Nat) := if v=«rabbi-yehudah-b-ilai» then 2*(shema+meals) else meals

theorem difference (s m : Nat) :
    test «rabbi-yehudah-b-ilai» s m-m=2*s+m := by
  simp [test] at * <;> omega

theorem infer (s m n : Nat) (h : s+m=n) :
    test «rabbi-yehudah-b-ilai» s m-m=n ↔ s=0 := by
  simp [test] at * <;> omega

end Talmud.SurroundingBlessings
