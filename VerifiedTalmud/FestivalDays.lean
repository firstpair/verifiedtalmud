import VerifiedTalmud.Catalog

/-!
# Avodah Zarah. Days around a festival and the scope of Kalenda

SOURCE: Bavli 6a:5–13, 7b:2–7, 8a:12–13 and Jerusalem Talmud 1:1–2.
MODELING: Test historical positions on the stated transactions. Hold
goods, parties and other exceptions fixed for the calendar comparisons.
The separate Kalenda tests assume the date and transaction are in scope.
No contemporary classification of a person or observance follows.
-/

namespace Talmud.FestivalDays
open Catalog

/-- Each period starts on a one-day observance. Offset d is between
zero and period - 1. Check the preceding and following occurrences. -/
def covered (prior after period d : Nat) : Prop :=
  d ≤ after ∨ period ≤ d + prior

def entire (prior after period : Nat) : Prop :=
  ∀ d, d < period → covered prior after period d

theorem cycle_criterion (prior after period : Nat) :
    entire prior after period ↔ period ≤ prior + 1 + after := by
  unfold entire covered
  constructor
  · intro h
    specialize h (after + 1)
    omega
  · intro h d hd
    omega

theorem open_interval (prior after period d : Nat) :
    (d < period ∧ ¬ covered prior after period d) ↔
      after < d ∧ d + prior < period := by
  unfold covered
  omega

theorem first_gap (prior after period : Nat) (h : prior + 1 + after < period) :
    after + 1 < period ∧ ¬ covered prior after period (after + 1) ∧
      ∀ d, d < after + 1 → covered prior after period d := by
  unfold covered
  exact ⟨by omega, by omega, fun d hd => by omega⟩

/-- Shmuel's calculation under Rabbi Yishmael's view. Rav Tahlifa
bar Avdimi transmits the report. No secure catalog entry for him. -/
def report (speaker authority : Person) (prior after : Nat) : Prop :=
  speaker = «shmuel-(amora)» ∧ authority = «rabbi-yishmael-b-elisha» ∧
  prior = 3 ∧ after = 3

theorem weekly (prior after : Nat)
    (h : report «shmuel-(amora)» «rabbi-yishmael-b-elisha» prior after) :
    entire prior after 7 ∧ ¬ entire prior after 8 := by
  rw [h.2.2.1, h.2.2.2, cycle_criterion, cycle_criterion]
  decide

theorem inclusive_gaps (d : Nat) :
    (d < 7 ∧ ¬ covered 2 2 7 d) ↔ d = 3 ∨ d = 4 := by
  rw [open_interval]
  omega

theorem required_margin (n : Nat) :
    entire n n 7 ↔ 3 ≤ n := by
  rw [cycle_criterion]
  omega

/-- The proposed inclusive count in 6a:8 leaves two gaps. If both
margins are at most three, any reduction leaves at least one gap. -/
theorem unique_weekly_margins (prior after : Nat) (a : prior ≤ 3) (b : after ≤ 3) :
    entire prior after 7 ↔ prior = 3 ∧ after = 3 := by
  rw [cycle_criterion]
  omega

/-! ## A single festival

Day zero starts a festival lasting span days. Its last day is span - 1.
Rav Ashi's argument concerns the opening Mishnah on 2a. The later
Sages' formulation on 7b receives multiple alternative readings.
-/

def restricted (prior span after : Nat) (d : Int) : Prop :=
  -(prior : Int) ≤ d ∧ d < (span : Int) + after

def beforeCount (speaker : Person) (n : Nat) : Prop :=
  (speaker = «rav-ashi» ∧ n = 3) ∨
  (speaker = «nahum-hamedi» ∧ n = 1)

theorem two_extra_days (n m span : Nat) (d : Int)
    (h : beforeCount «rav-ashi» n) (k : beforeCount «nahum-hamedi» m) :
    (restricted n span 0 d ∧ ¬ restricted m span 0 d) ↔ d = -3 ∨ d = -2 := by
  have ne : «rav-ashi» ≠ «nahum-hamedi» := by decide
  simp [beforeCount, ne, Ne.symm ne] at h k
  unfold restricted
  omega

theorem extra_days_after (prior after span : Nat) (d : Int)
    (h : report «shmuel-(amora)» «rabbi-yishmael-b-elisha» prior after) :
    (restricted prior span after d ∧ ¬ restricted prior span 0 d) ↔
      (span : Int) ≤ d ∧ d < (span : Int) + 3 := by
  rw [h.2.2.2]
  unfold restricted
  omega

/-- A festival can count as one unit of the formulation while
occupying more than one calendar day (6a:10–11). -/
def units (prior : Nat) := prior + 1
def days (prior span : Nat) := prior + span

theorem unit_difference (prior span : Nat) (positive : 0 < span) :
    units prior + (span - 1) = days prior span ∧
    (units prior = days prior span ↔ span = 1) := by
  unfold units days
  omega

theorem kalenda_example :
    units 2 = 3 ∧ days 2 8 = 10 ∧ days 3 8 = 11 := by decide

/-! ## Days of preparation in Jerusalem Talmud 1:1:2

The text gives the lengths but does not explicitly identify the single
diaspora day. Compare only the numbers, keeping the Bavli's alternatives
of a day before and the festival itself distinct.
-/

def localReport (speaker : Person) (diaspora : Nat) : Prop :=
  speaker = «nahum-hamedi» ∧ diaspora = 1

theorem different_lengths (diaspora : Nat) (h : localReport «nahum-hamedi» diaspora) :
    3 = diaspora + 2 ∧ ¬ ∃ n, n = diaspora ∧ n = 3 := by
  rw [h.2]
  omega

/-- Compare just the named one-day selections. Nahum specifies the
preceding day. Shmuel names the festival itself in the diaspora. -/
def selected (speaker : Person) (day : Int) : Prop :=
  (speaker = «nahum-hamedi» ∧ day = -1) ∨
  (speaker = «shmuel-(amora)» ∧ day = 0)

theorem same_count_distinct_days (d e : Int)
    (a : selected «nahum-hamedi» d) (b : selected «shmuel-(amora)» e) :
    d + 1 = e ∧ d ≠ e := by
  have ne : «nahum-hamedi» ≠ «shmuel-(amora)» := by decide
  simp [selected, ne, Ne.symm ne] at a b
  omega

/-! ## Kalenda. Scope is limited to the parties in the cited questions.
Participation is an input. No inference about wives, dependents or
parades is made from these two tests. -/

def bavli (speaker : Person) (participates : Prop) : Prop :=
  speaker = «rabbi-yehoshua-b-levi» ∨
    (speaker = «rabbi-yochanan-b-napacha» ∧ participates)

def jerusalem (speaker : Person) (participates : Prop) : Prop :=
  speaker = rav ∨ (speaker = «rabbi-yochanan-b-napacha» ∧ participates)

theorem roman_towns (p : Prop) :
    (bavli «rabbi-yehoshua-b-levi» p ∧ ¬ bavli «rabbi-yochanan-b-napacha» p) ↔
      ¬ p := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [bavli, ne]

theorem kalenda_scope (p : Prop) :
    (jerusalem rav p ∧ ¬ jerusalem «rabbi-yochanan-b-napacha» p) ↔ ¬ p := by
  have ne : «rabbi-yochanan-b-napacha» ≠ rav := by decide
  simp [jerusalem, ne]

theorem parallel_scope (p : Prop) :
    (bavli «rabbi-yochanan-b-napacha» p ↔ jerusalem «rabbi-yochanan-b-napacha» p) ∧
    (bavli «rabbi-yehoshua-b-levi» p ↔ jerusalem rav p) := by
  have a : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  have b : «rabbi-yochanan-b-napacha» ≠ rav := by decide
  simp [bavli, jerusalem, a, b]

end Talmud.FestivalDays
