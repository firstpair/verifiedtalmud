import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 14a:8-10. Rabbi Shimon’s reading aligns three elements with three goats. Rabbi Yehuda’s reading initially needs only one confession plus blood.
MODEL: Count distinct roles before the school’s separate personal and household rationale.
-/
namespace Talmud.ConfessionRoles
open Catalog

def test (v : Person) (confessions : Nat) := confessions+1=(if v=«shimon-bar-yochai» then 3 else 2)

theorem solve (n : Nat) :
    test «shimon-bar-yochai» n ↔ test «rabbi-yehudah-b-ilai» (n-1) ∧ n>1 := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

theorem extra (n : Nat) (h : test «rabbi-yehudah-b-ilai» n) :
    test «shimon-bar-yochai» (n+1) ∧ ¬test «shimon-bar-yochai» n := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> omega

end Talmud.ConfessionRoles
