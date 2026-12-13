import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:4:5. Rabbi Abbahu identifies Rabbi Yohanan as invalidating the Beth Shean bond and Reish Lakish as validating it.
MODEL: For the objection about loss on either side, treat an enforceable claim of n units as a receipt x for one party and nonpayment y as the other party’s saving. Leave future lending incentives outside these totals.
-/
namespace Talmud.BethSheanBondBalance
open Catalog

def test (v : Person) (n x y : Nat) := x+y=n ∧ (v=«rabbi-yochanan-b-napacha» ∧ x=0 ∨ v=«rabbi-shimon-b-lakish» ∧ y=0)

theorem criterion (n x y : Nat) :
    test «rabbi-yochanan-b-napacha» n x y ∧ test «rabbi-shimon-b-lakish» n x y ↔ n=0 ∧ x=0 ∧ y=0 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (n x y : Nat) (h : test «rabbi-yochanan-b-napacha» n x y) :
    test «rabbi-shimon-b-lakish» n y x ∧ (x<y ↔ 0<n) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BethSheanBondBalance
