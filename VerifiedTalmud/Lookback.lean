import VerifiedTalmud.Catalog

/-!
Niddah 2a and Jerusalem Niddah 1:1. Hours are integer ticks. We measure
how far back a finding reaches for the objects discussed in the text,
without deciding the status of an object at the limiting instant.
The opening dispute is for the ordinary case without a fixed cycle.
-/
namespace Talmud.Lookback
open Catalog

def spanHours (teacher : Option Person) (sinceCheck : Nat) : Nat :=
  if teacher = some shammai then 0
  else if teacher = some hillel then sinceCheck else min sinceCheck 24

theorem three_distinct (t : Nat) :
    (spanHours (some shammai) t < spanHours none t ∧
     spanHours none t < spanHours (some hillel) t) ↔ 24 < t := by
  change (0 < min t 24 ∧ min t 24 < t) ↔ 24 < t
  omega

theorem agreement_with_hillel (t : Nat) :
    spanHours none t = spanHours (some hillel) t ↔ t ≤ 24 := by
  change min t 24 = t ↔ t ≤ 24
  omega

theorem agreement_with_shammai (t : Nat) :
    spanHours none t = spanHours (some shammai) t ↔ t = 0 := by
  change min t 24 = 0 ↔ t = 0
  omega

def start (teacher : Option Person) (check seen : Nat) :=
  seen - spanHours teacher (seen - check)

theorem later_limit (c s : Nat) (h : c ≤ s) :
    start none c s = max (start (some hillel) c s) (s - 24) := by
  change s - min (s - c) 24 = max (s - (s - c)) (s - 24)
  omega

-- Monday starts at hour zero. Thursday starts at 72.
theorem wednesday (m th : Fin 24) :
    start (some hillel) m (72 + th.val) = m.val ∧
    start none m (72 + th.val) = 48 + th.val := by
  change 72 + th.val - (72 + th.val - m.val) = m.val ∧
    72 + th.val - min (72 + th.val - m.val) 24 = 48 + th.val
  omega

theorem weekday_variant (m tu th : Fin 24) :
    start none m (72 + th.val) = start none (24 + tu.val) (72 + th.val) ∧
    start (some hillel) m (72 + th.val) <
      start (some hillel) (24 + tu.val) (72 + th.val) := by
  obtain ⟨a, b⟩ := wednesday m th
  rw [a,b]
  change 48 + th.val = 72 + th.val - min (72 + th.val - (24 + tu.val)) 24 ∧
    m.val < 72 + th.val - (72 + th.val - (24 + tu.val))
  omega

theorem same_day (morning afternoon : Fin 24) (h : morning < afternoon) :
    start none morning afternoon = morning.val ∧
    start none morning afternoon < start (some shammai) morning afternoon := by
  change morning.val < afternoon.val at h
  change afternoon.val - min (afternoon.val - morning.val) 24 = morning.val ∧
    afternoon.val - min (afternoon.val - morning.val) 24 < afternoon.val - 0
  omega

/- Jerusalem 1:1:9. Assume a valid earlier check and one candidate
cloth at a later hour. The two readings accept opposite cloths. -/
inductive Cloth | before | after deriving DecidableEq
def accepts (p : Person) (cloth : Cloth) : Bool :=
  decide ((p = «levi-b-sisi» ∧ cloth = .after) ∨ (p = «rav-zera» ∧ cloth = .before))

def onset (p : Person) (cloth : Cloth) (first next seen : Nat) :=
  start none (if accepts p cloth then next else first) seen

theorem cloth_difference (first next seen : Nat) (h : first < next) (k : next ≤ seen) (c : Cloth) :
    onset «levi-b-sisi» c first next seen ≠ onset «rav-zera» c first next seen ↔
    seen < next + 24 := by
  cases c
  · change seen - min (seen - first) 24 ≠ seen - min (seen - next) 24 ↔ _
    omega
  · change seen - min (seen - next) 24 ≠ seen - min (seen - first) 24 ↔ _
    omega

theorem cloth_before (first next seen : Nat) (h : first < next) (k : next ≤ seen)
    (short : seen < first + 24) :
    onset «levi-b-sisi» .before first next seen = first ∧
    onset «rav-zera» .before first next seen = next := by
  change seen - min (seen - first) 24 = first ∧ seen - min (seen - next) 24 = next
  omega

theorem cloth_after (first next seen : Nat) (h : first < next) (k : next ≤ seen)
    (short : seen < first + 24) :
    onset «levi-b-sisi» .after first next seen = next ∧
    onset «rav-zera» .after first next seen = first := by
  change seen - min (seen - next) 24 = next ∧ seen - min (seen - first) 24 = first
  omega

end Talmud.Lookback
