import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 83a:6-7. Rav Safra equates two witnesses with a hundred. The discussion distinguishes financial estimates that follow numerical majority.
MODEL: Compare opposing counts at least two, not the separate life-risk rule.
-/
namespace Talmud.CompetingCounts
open Catalog

def test (v : Person) (count : Nat) := if v=«rav-safra» then min count 2 else count

theorem tie (a b : Nat) (h : 2≤a) (k : a<b) :
    test «rav-safra» a=test «rav-safra» b ∧ a≠b := by
  simp [test] at * <;> omega

theorem recover (a b : Nat) (h : a<b) :
    test «rav-safra» a<test «rav-safra» b ↔ a<2 := by
  simp [test] at * <;> omega

end Talmud.CompetingCounts
