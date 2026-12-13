import VerifiedTalmud.Catalog

/-!
# Festival and weekday counts in the Jerusalem Talmud

Rosh Hashanah 1:1:6 counts pilgrimage festivals, 1:4:2 locates
Shavuot by counting days. Megillah 1:2:2 tests the weekday of Purim
against the Great Fast. These three counts have independent assumptions.
No modern fixed-calendar restrictions are imported.
-/

namespace Talmud.JerusalemCalendar
open Catalog

/-! ## The first or the last festival of a sequence, RH 1:1:6

MODELING: Count completed festivals. The first one encountered has
offset zero. The order is Passover, Shavuot, Sukkot, then Passover.
Rabbi Shimon's identification with bar Yohai is an editorial convention.
-/

inductive Festival where
  | passover | shavuot | sukkot

open Festival

def phase : Festival → Nat
  | passover => 0
  | shavuot => 1
  | sukkot => 2

def isPassover (start : Festival) (offset : Nat) : Prop :=
  (phase start + offset) % 3 = 0

/-- Number of festivals up to and including the next Passover. -/
def untilPassover : Festival → Nat
  | passover => 1
  | shavuot => 3
  | sukkot => 2

/-- A sequence beginning at Passover needs two further festivals.
The alternative count closes at Passover itself. -/
def reached (speaker : Person) (start : Festival) (n : Nat) : Prop :=
  ∃ k, isPassover start k ∧
    ((speaker = «shimon-bar-yochai» ∧ k + 3 ≤ n) ∨
     (speaker = «rabbi-elazar-b-shimon» ∧ k + 1 ≤ n))

theorem first_passover (start : Festival) :
    isPassover start (untilPassover start - 1) ∧
    ∀ k, isPassover start k → untilPassover start ≤ k + 1 := by
  cases start <;> simp [isPassover, phase, untilPassover] <;> omega

private theorem different : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide

theorem shimon_threshold (start : Festival) (n : Nat) :
    reached «shimon-bar-yochai» start n ↔ untilPassover start + 2 ≤ n := by
  simp [reached, different]
  obtain ⟨hp, least⟩ := first_passover start
  constructor
  · rintro ⟨k, hk, h⟩
    have := least k hk
    omega
  · intro h
    have pos : 0 < untilPassover start := by cases start <;> decide
    exact ⟨_, hp, by omega⟩

theorem elazar_threshold (start : Festival) (n : Nat) :
    reached «rabbi-elazar-b-shimon» start n ↔ untilPassover start ≤ n := by
  simp [reached, Ne.symm different]
  obtain ⟨hp, least⟩ := first_passover start
  constructor
  · rintro ⟨k, hk, h⟩
    have := least k hk
    omega
  · intro h
    have pos : 0 < untilPassover start := by cases start <;> decide
    exact ⟨_, hp, by omega⟩

theorem two_festivals_apart (start : Festival) (n : Nat) :
    reached «shimon-bar-yochai» start (n + 2) ↔ reached «rabbi-elazar-b-shimon» start n := by
  rw [shimon_threshold, elazar_threshold]
  omega

theorem disagreement (start : Festival) (n : Nat) :
    (reached «rabbi-elazar-b-shimon» start n ∧ ¬ reached «shimon-bar-yochai» start n) ↔
    n = untilPassover start ∨ n = untilPassover start + 1 := by
  rw [shimon_threshold, elazar_threshold]
  omega

/-- The Sages count all three annual festivals from whichever comes first. -/
def fullCycle (n : Nat) : Prop := 3 ≤ n

theorem sages_between (start : Festival) (n : Nat) :
    (reached «shimon-bar-yochai» start n → fullCycle n) ∧
    (fullCycle n → reached «rabbi-elazar-b-shimon» start n) := by
  rw [shimon_threshold, elazar_threshold]
  cases start <;> simp [fullCycle, untilPassover] <;> omega

theorem all_agree (start : Festival) (n : Nat) :
    (reached «shimon-bar-yochai» start n ∧ fullCycle n ∧
     reached «rabbi-elazar-b-shimon» start n) ↔ untilPassover start + 2 ≤ n := by
  have := sages_between start n
  rw [shimon_threshold, elazar_threshold] at *
  grind

theorem worst_start (n : Nat) :
    (∀ start, reached «shimon-bar-yochai» start n) ↔ 5 ≤ n := by
  simp only [shimon_threshold]
  constructor
  · intro h
    exact h shavuot
  · intro h start
    cases start <;> simp [untilPassover] <;> omega

/-! ## Shavuot, RH 1:4:2

MODELING: Day one of the fifty-day count is 16 Nisan. Both Nisan
and Iyar independently have 29 or 30 days. Consecutive month lengths
are inputs, without assuming that one always follows the other.
-/
def lunar (n : Nat) : Prop := n = 29 ∨ n = 30
def fiftieth (nisan iyar sivanDay : Nat) : Prop :=
  (nisan - 15) + iyar + sivanDay = 50

theorem shavuot_dates (a b d : Nat) (ha : lunar a) (hb : lunar b) :
    fiftieth a b d ↔
    (a = 30 ∧ b = 30 ∧ d = 5) ∨ (a ≠ b ∧ d = 6) ∨ (a = 29 ∧ b = 29 ∧ d = 7) := by
  unfold lunar at *
  unfold fiftieth
  omega

theorem dates_identify_total (a b a' b' d d' : Nat)
    (ha : lunar a) (ha' : lunar a') (h : fiftieth a b d) (h' : fiftieth a' b' d') :
    d = d' ↔ a + b = a' + b' := by
  unfold lunar at *
  unfold fiftieth at h h'
  omega

theorem sixth_ambiguous :
    fiftieth 29 30 6 ∧ fiftieth 30 29 6 := by
  unfold fiftieth
  decide

/-! ## Purim and the Great Fast, Megillah 1:2:2

Sunday = 0, Shabbat = 6. One reconstruction of Rabbi Yose's weekday
relation uses a 29-day Adar adjacent to Nisan plus 177 days from Nisan
through Elul. From 14 Adar to 10 Tishrei subtract four days. We derive
the exact residue needed, and make no claim of a universal month table.
The local text supplies the second exclusion in editorial brackets.
-/

def fastDay (purim elapsed : Nat) : Nat := (purim + elapsed) % 7

def yose (speaker : Person) (elapsed : Nat) : Prop :=
  speaker = «rabbi-yose-b-chalafta» ∧ fastDay 1 elapsed = 0 ∧ fastDay 6 elapsed = 5

theorem needed_shift (n : Nat) :
    yose «rabbi-yose-b-chalafta» n ↔ n % 7 = 6 := by
  simp [yose, fastDay]
  omega

theorem standard_example :
    yose «rabbi-yose-b-chalafta» (29 + 177 - 4) ∧
    ¬ yose «rabbi-yose-b-chalafta» (30 + 177 - 4) := by
  rw [needed_shift, needed_shift]
  decide

theorem weekday_exclusions (d n : Nat) (hd : d < 7)
    (h : yose «rabbi-yose-b-chalafta» n) :
    (fastDay d n = 0 ∨ fastDay d n = 5) ↔ d = 1 ∨ d = 6 := by
  rw [needed_shift] at h
  unfold fastDay
  omega

theorem linked_tests (n : Nat) :
    (fastDay 1 n = 0 ↔ yose «rabbi-yose-b-chalafta» n) ∧
    (fastDay 6 n = 5 ↔ yose «rabbi-yose-b-chalafta» n) := by
  rw [needed_shift]
  unfold fastDay
  omega

end Talmud.JerusalemCalendar
