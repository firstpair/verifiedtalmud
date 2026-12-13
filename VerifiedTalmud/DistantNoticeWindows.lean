import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 7:7:6. The response to Alexis distinguishes thirty days of proclamation and three successive notice windows for distance.
MODEL: Measure positive days within successive thirty-day blocks without assuming that dispatch occurs exactly on the last day.
-/
namespace Talmud.DistantNoticeWindows
open Catalog

def test (a b c : Nat) := 1≤a ∧ a≤30 ∧ 30<b ∧ b≤60 ∧ 60<c ∧ c≤90

theorem criterion (a b c : Nat) (h : test a b c) :
    a<b ∧ b<c ∧ 31≤c-a := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (h : test a b c) :
    c-a=31 ↔ a=30 ∧ c=61 := by
  simp [test] at * <;> grind

end Talmud.DistantNoticeWindows
