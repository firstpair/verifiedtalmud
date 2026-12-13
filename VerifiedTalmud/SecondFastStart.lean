import VerifiedTalmud.Catalog

namespace Talmud.SecondFastStart
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:13:1–2.
MODELING: Compare only starts on Monday or Thursday. For the second three-day series retain the alternating Monday and Thursday pattern, restarting on Monday for Yose. Use elapsed days from the Monday ending the first series. Leave the final seven aside. -/

def day (p : Person) (slot : Nat) :=
  if p = «rabbi-yose-b-chalafta» then 7 + (if slot = 1 then 3 else if slot = 2 then 7 else 0)
  else 0
def ordinary (s : Nat) := if s = 0 then 3 else if s = 1 then 7 else 10

theorem delays (i : Nat) (h : i < 3) :
    day «rabbi-yose-b-chalafta» i - ordinary i = if i = 1 then 3 else 4 := by
  simp [day,ordinary]
  <;> grind

theorem overlap (i j : Nat) (a : i < 3) (b : j < 3) :
    day «rabbi-yose-b-chalafta» i = ordinary j ↔ j = i+1 := by
  simp [day,ordinary]
  <;> grind

theorem interval (i : Nat) (h : i < 2) :
    day «rabbi-yose-b-chalafta» (i+1) - day «rabbi-yose-b-chalafta» i +
      (ordinary (i+1)-ordinary i) = 7 := by
  simp [day,ordinary]
  <;> grind

end Talmud.SecondFastStart
