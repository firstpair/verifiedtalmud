import VerifiedTalmud.FastDuties
/-! Taanit 12b:9–10, 15b:8, 18b:11. Index communal fasts from one.
MODEL: use the earliest successive Monday or Thursday allowed, no
external interruptions. Extend the anonymous alternation into the
last seven explicitly as a model. Day zero is Monday. -/
namespace Talmud.FastCalendar
open Catalog

def ordinary (n : Nat) := (n-1)/2 * 7 + (if n%2 = 0 then 3 else 0)
def date (policy : Option Person) (n : Nat) :=
  if policy = some «rabbi-yose-b-chalafta» then
    if n ≤ 3 then ordinary n else if n ≤ 6 then 14 + ordinary (n-3)
    else 28 + ordinary (n-6)
  else ordinary n

theorem weekdays (n : Nat) :
    ordinary n % 7 = if n%2 = 0 then 3 else 0 := by
  unfold ordinary; split <;> omega

theorem step (n : Nat) (hn : 1 ≤ n) :
    ordinary (n+1) - ordinary n = if n%2 = 0 then 4 else 3 := by
  unfold ordinary; split <;> split <;> omega

theorem relative (n : Nat) (h : FastDuties.active n) :
    date (some «rabbi-yose-b-chalafta») n = date none n +
      (if n ≤ 3 then 0 else if n ≤ 6 then (if n%2 = 0 then 4 else 3) else 7) := by
  unfold FastDuties.active at h
  simp only [date,ordinary,reduceCtorEq,↓reduceIte]
  repeat' first | omega | split

theorem break_days (n : Nat) (h : 1 ≤ n) (k : n < 13) :
    date (some «rabbi-yose-b-chalafta») (n+1) - date (some «rabbi-yose-b-chalafta») n = 7 ↔
    n = 3 ∨ n = 6 := by
  rw [relative _ ⟨by omega,by omega⟩, relative _ ⟨h,by omega⟩]
  simp [date,ordinary]
  repeat' first | omega | split

theorem same_weekday (n : Nat) (h : FastDuties.active n) :
    date (some «rabbi-yose-b-chalafta») n % 7 = date none n % 7 ↔
    n ≤ 3 ∨ 7 ≤ n := by
  rw [relative n h]
  unfold FastDuties.active at h
  simp [date,ordinary]
  repeat' first | omega | split

theorem final_week (n : Nat) (h : FastDuties.active n) (hn : 7 ≤ n) :
    date (some «rabbi-yose-b-chalafta») n = date none n + 7 := by
  rw [relative n h]; simp [show ¬n ≤ 3 by omega,show ¬n ≤ 6 by omega]

def completed (policy : Option Person) (day count : Nat) :=
  ∀ n, 1 ≤ n → n ≤ count → date policy n < day

theorem first_three (p : Option Person) (day : Nat) :
    completed p day 3 ↔ 7 < day := by
  constructor
  · intro h
    have e := h 3 (by decide) (by decide)
    simpa [date,ordinary] using e
  · intro h n hn hk
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl <;> simp [date,ordinary] <;> omega

theorem first_one (p : Option Person) (day : Nat) :
    completed p day 1 ↔ 0 < day := by
  constructor
  · intro h
    simpa [date,ordinary] using h 1 (by decide) (by decide)
  · intro h n hn hk
    have : n = 1 := by omega
    subst n; simpa [date,ordinary]

-- Rabbi Asi is named at Taanit 18b:11.
def begun (speaker : Option Person) (policy : Option Person) (day : Nat) :=
  (speaker = some «rav-aha» ∧ completed policy day 3) ∨
  (speaker = some «rabbi-assi» ∧ completed policy day 1)

theorem early_holiday (p : Option Person) (d : Nat) :
    (begun (some «rabbi-assi») p d ∧ ¬ begun (some «rav-aha») p d) ↔ 1 ≤ d ∧ d ≤ 7 := by
  simp [begun,first_three,first_one,show «rabbi-assi» ≠ «rav-aha» by decide,show «rav-aha» ≠ «rabbi-assi» by decide]; omega

theorem scheduled_only (p : Option Person) (n : Nat) (h : FastDuties.active n) :
    (begun (some «rabbi-assi») p (date p n) ∧ ¬ begun (some «rav-aha») p (date p n)) ↔
      n = 2 ∨ n = 3 := by
  rw [early_holiday]
  unfold FastDuties.active at h
  unfold date ordinary
  repeat' first | omega | split
end Talmud.FastCalendar
