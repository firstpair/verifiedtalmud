import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 84a:10-13. Rabbi Yehuda excludes three failures from retention on the altar. Rabbi Shimon explicitly includes those failures.
MODEL: Count independent ascended offerings in disjoint night, spill and outside cases, with no other defects.
-/
namespace Talmud.ThreeExclusions
open Catalog

def test (v : Person) (night spill outside : Nat) := if v=«rabbi-yehudah-b-ilai» then 0 else night+spill+outside

theorem agreement (a b c : Nat) :
    test «rabbi-yehudah-b-ilai» a b c=test «shimon-bar-yochai» a b c ↔ a=0 ∧ b=0 ∧ c=0 := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

theorem pool (a b c x y : Nat) (h : test «shimon-bar-yochai» a b c=test «shimon-bar-yochai» x y c) :
    a-x=y-b := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at h; omega

end Talmud.ThreeExclusions
