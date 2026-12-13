import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 50a:10. Rabbi Yose son of Rabbi Yehuda requires a ten-handbreadth partition or four from both kinds of traffic.
MODEL: Count distances and height in handbreadths. Model only the stated routes to exemption.
-/
namespace Talmud.FoundationMargins
open Catalog

def test (v : Person) (wall foot animal : Nat) := v=«rabbi-yose-b-yehudah» ∧ (10≤wall ∨ 4≤foot ∧ 4≤animal)

theorem offset (w f a n : Nat) (h : w<10) :
    test «rabbi-yose-b-yehudah» w (f+n) (a+n) ↔ 4-min f a≤n := by
  simp [test] at * <;> omega

theorem exclusive (w f a : Nat) :
    (test «rabbi-yose-b-yehudah» w f a ∧ ¬test «rabbi-yose-b-yehudah» (w-1) f a) ↔ w=10 ∧ min f a<4 := by
  simp [test] at * <;> omega

end Talmud.FoundationMargins
