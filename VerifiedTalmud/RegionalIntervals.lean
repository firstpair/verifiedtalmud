import VerifiedTalmud.Catalog

namespace Talmud.RegionalIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:4:2.
MODELING: Compare only the stated durations reported by Zeira. Use whole days and a variable length for three months, greater than fourteen days. Do not infer a verdict on the last permissible day. -/

def duration (p : Person) (city shoes : Bool) (months : Nat) :=
  if p = «rav-zera» then
    if shoes then (if city then 1 else months)
    else (if city then 7 else 14)
  else 0

theorem inversion (m : Nat) (h : 14 < m) (c : Bool) :
    duration «rav-zera» c true m < duration «rav-zera» c false m ↔ c = true := by
  cases c <;> simp [duration] <;> omega

theorem towns (m : Nat) (h : 14 < m) (s : Bool) :
    duration «rav-zera» true s m < duration «rav-zera» false s m := by
  cases s <;> simp [duration] <;> omega

theorem identify (m : Nat) (h : 14 < m) (c d s t : Bool) :
    duration «rav-zera» c s m = duration «rav-zera» d t m ↔ c = d ∧ s = t := by
  cases c <;> cases d <;> cases s <;> cases t <;> simp [duration] <;> omega

end Talmud.RegionalIntervals
