import VerifiedTalmud.Catalog

namespace Talmud.MiddleBreach
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 7:2:6.
MODELING: Majority is supplied in cubits and remaining standing width in handbreadths. Test reaching the stated measure only for a middle breach and leave equality at ten unclassified. -/

def test (majority : Nat) (gap : Nat) (standing : Nat) := 4≤standing ∧ (majority<10 ∧ majority≤gap ∨ 10<majority ∧ 10≤gap)

theorem shortBreach (majority : Nat) (gap : Nat) (standing : Nat) : gap<10 → (test majority gap standing ↔ 4≤standing ∧ majority≤gap) := by
  unfold test at *
  grind

theorem longBreach (majority : Nat) (gap : Nat) (standing : Nat) : 10≤gap → 4≤standing → (test majority gap standing ↔ majority≠10) := by
  unfold test at *
  grind

end Talmud.MiddleBreach
