import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:1:1. The lulav reaches seven when the Sabbath is first and the willow when it is seventh.
MODEL: Use the unique Sabbath position in a seven-day festival. Count the two practices separately even when both occur the same day.
-/
namespace Talmud.LulavWillowCalendar
open Catalog

def test (d l w : Nat) := 1≤d ∧ d≤7 ∧ ((d=1 ∧ l=7) ∨ (d≠1 ∧ l=6)) ∧ ((d=7 ∧ w=7) ∨ (d≠7 ∧ w=6))

theorem criterion (d l w : Nat) (h : test d l w) :
    l+w≤13 ∧ (l+w=13 ↔ d=1 ∨ d=7) := by
  simp [test] at * <;> grind

theorem boundary (d l w : Nat) (h : test d l w) :
    l=w ↔ 1<d ∧ d<7 := by
  simp [test] at * <;> grind

end Talmud.LulavWillowCalendar
