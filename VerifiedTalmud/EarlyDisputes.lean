import VerifiedTalmud.Catalog

/-!
# Shabbat 15a:3–7. Three disagreements between Hillel and Shammai

The names refer to the two teachers, not their schools. MODELING:
positive integer subdivisions per unit. Compare flour volumes within
one measuring system at a time, and drawn water in an incomplete bath.
The third dispute concerns the duration of a retrospective ritual rule.
-/

namespace Talmud.EarlyDisputes
open Catalog

private theorem distinct : Person.hillel ≠ Person.shammai := by decide

/-- k is the size of the original kav. -/
def flour (p : Person) (k volume : Nat) : Prop :=
  (p = Person.shammai ∧ k ≤ volume) ∨ (p = Person.hillel ∧ 2*k ≤ volume)

def sages (k volume : Nat) : Prop := 3*k ≤ 2*volume

theorem flour_gap (k v : Nat) :
    (flour Person.shammai k v ∧ ¬ flour Person.hillel k v) ↔ k ≤ v ∧ v < 2*k := by
  simp [flour, distinct, Ne.symm distinct]

theorem sages_between (k v : Nat) :
    (flour Person.hillel k v → sages k v) ∧ (sages k v → flour Person.shammai k v) := by
  simp [flour, sages, distinct, Ne.symm distinct]
  omega

theorem midpoint (half : Nat) (pos : 0 < half) :
    flour Person.shammai (2*half) (3*half) ∧ sages (2*half) (3*half) ∧
    ¬ flour Person.hillel (2*half) (3*half) := by
  simp [flour, sages, distinct, Ne.symm distinct]
  omega

/-- Compare the Sages' earlier and later volumes under the explicit
assumption of an unchanged physical threshold. -/
def revised (k v : Nat) : Prop := 5*k ≤ 4*v

theorem scale_required (old newK : Nat) :
    (∀ v, sages (4*old) v ↔ revised (4*newK) v) ↔ 6*old = 5*newK := by
  unfold sages revised
  constructor
  · intro h
    have := h (6*old)
    have := h (5*newK)
    omega
  · intro h v
    omega

/-- Rabbi Yose requires an excess over five quarters. -/
def above (p : Person) (k v : Nat) : Prop :=
  p = «rabbi-yose-b-chalafta» ∧ 5*k < 4*v

theorem five_quarters (k v : Nat) :
    (revised k v ∧ ¬ above «rabbi-yose-b-chalafta» k v) ↔ 4*v = 5*k := by
  simp [revised, above]
  omega

/-! ## Drawn water. One hin = twelve log, one kav = four log
(English explanations of Shabbat 15a:4 and Eruvin 83a:7).
The accepted testimony names Shemaya and Avtalyon jointly.
The catalog's biblical Shemaiah is not used for the teacher.
-/

def water (p : Person) (unit v : Nat) : Prop :=
  (p = Person.hillel ∧ 12*unit ≤ v) ∨ (p = Person.shammai ∧ 9*(4*unit) ≤ v)

def testimony (teacher coTeacher : Person) (unit v : Nat) : Prop :=
  teacher = «shemaya-the-teacher» ∧ coTeacher = avtalyon ∧ 3*unit ≤ v

theorem water_gap (u v : Nat) :
    (water Person.hillel u v ∧ ¬ water Person.shammai u v) ↔
      12*u ≤ v ∧ v < 36*u := by
  simp [water, distinct, Ne.symm distinct]
  omega

theorem earlier_threshold (u v : Nat) :
    (testimony «shemaya-the-teacher» avtalyon u v ∧ ¬ water Person.hillel u v ∧
      ¬ water Person.shammai u v) ↔ 3*u ≤ v ∧ v < 12*u := by
  simp [testimony, water, distinct, Ne.symm distinct]
  omega

theorem reversed_strictness (k u : Nat) (hk : 0 < k) (hu : 0 < u) :
    (flour Person.shammai k k ∧ ¬ flour Person.hillel k k) ∧
    (water Person.hillel u (12*u) ∧ ¬ water Person.shammai u (12*u)) := by
  rw [flour_gap, water_gap]
  omega

/-! ## Retrospective interval. The beginning of the flow is unknown.
gap counts time from the previous clear examination to discovery.
-/

def interval (p : Person) (gap duration : Nat) : Prop :=
  (p = Person.shammai ∧ duration = 0) ∨ (p = Person.hillel ∧ duration = gap)

theorem retrospective (gap day s h : Nat) (pos : 0 < day)
    (a : interval Person.shammai gap s) (b : interval Person.hillel gap h) :
    s ≤ min gap day ∧ min gap day ≤ h ∧
      (min gap day = h ↔ gap ≤ day) ∧ (min gap day = s ↔ gap = 0) := by
  simp [interval, distinct, Ne.symm distinct] at a b
  omega

theorem all_different (gap day s h : Nat) (pos : 0 < day)
    (a : interval Person.shammai gap s) (b : interval Person.hillel gap h) :
    (s < min gap day ∧ min gap day < h) ↔ day < gap := by
  simp [interval, distinct, Ne.symm distinct] at a b
  omega

theorem excluded_time (gap day s h : Nat) (a : interval Person.shammai gap s)
    (b : interval Person.hillel gap h) :
    (min gap day - s) + (h - min gap day) = gap ∧ h - min gap day = gap - day := by
  simp [interval, distinct, Ne.symm distinct] at a b
  omega

/-! Restrict the count to the five examples actually raised in 15a:3–7.
Silence is a reason for exclusion here, without an inference of assent. -/
inductive Case where
  | dough | bath | examination | layingHands | grapes
  deriving DecidableEq

def candidates := [Case.dough, .bath, .examination, .layingHands, .grapes]

def counted (reporter first second : Person) : List Case :=
  if reporter = «rav-huna» ∧ first = Person.shammai ∧ second = Person.hillel then
    candidates.filter (fun c => c != .layingHands && c != .grapes)
  else []

theorem hunas_count :
    counted «rav-huna» Person.shammai Person.hillel = [.dough, .bath, .examination] ∧
    (counted «rav-huna» Person.shammai Person.hillel).length = 3 := by decide

end Talmud.EarlyDisputes
