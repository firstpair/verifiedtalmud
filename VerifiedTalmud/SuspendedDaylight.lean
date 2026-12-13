import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:3:6. The account of Rabbi’s funeral says the day lasted until each person had returned, drawn water and lit a lamp.
MODEL: Compare two attendees measured from a common departure and include the time for each person’s remaining tasks.
-/
namespace Talmud.SuspendedDaylight
open Catalog

def test (v : Person) (a x b y d : Nat) := v=«rabi» ∧ (a+x≤d ∧ b+y≤d)

theorem criterion (a x b y d : Nat) (h : a+x≤b+y) :
    test «rabi» a x b y d ↔ b+y≤d := by
  simp [test] at * <;> grind

theorem boundary (a x b y d k : Nat) :
    test «rabi» a x b y (d+k) ↔ max (a+x-d) (b+y-d)≤k := by
  simp [test] at * <;> omega

end Talmud.SuspendedDaylight
