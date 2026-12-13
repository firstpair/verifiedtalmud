import VerifiedTalmud.David

/-!
# Morning Shema, Mishnah Berakhot 1:2 and Bavli Berakhot 9b:9–14, 10b:31–35

DISPUTE: opening by color recognition and the deadline for finishing are
distinct. The comparison below varies them independently. It does not
ascribe all four combinations to the speakers.
MODELING: ticks since dawn on the same idealized clock as David.lean.
The third hour ends at three elapsed hours. We include a recitation
finished at the deadline. We assume no order between the visual tests,
no fixed time for sunrise, and no practical method of reckoning the day.
-/

namespace Talmud.Morning
open Catalog

inductive Test | blueWhite | blueLeekGreen
  deriving DecidableEq

def teacher : Test → Option Person
  | .blueWhite => none
  | .blueLeekGreen => some Person.eliezer

structure Sky where
  clock : David.Clock
  sunrise : Nat
  visible : Test → Nat

/-- SOURCE: 10b:31, Rav Yehuda reports Shmuel's acceptance of Rabbi Yehoshua's
deadline. The Mishnah speaks of princes, while 9b:9 and 3b:15 speak of kings. -/
def reportedDeadline (s : Sky) (reporter authority view : Person) (limit : Nat) : Prop :=
  reporter = «rav-yehudah-b-yechezkel» ∧ authority = «shmuel-(amora)» ∧
  view = «rabbi-yehoshua-b-hananyah» ∧ limit = 3 * s.clock.ticks

/-- A positive-length reading begins no earlier than recognition and
finishes by the specified limit. -/
def fits (s : Sky) (test : Test) (start duration limit : Nat) : Prop :=
  0 < duration ∧ s.visible test ≤ start ∧ start + duration ≤ limit

theorem feasible_iff (s : Sky) (test : Test) (duration limit : Nat) :
    (∃ start, fits s test start duration limit) ↔
    0 < duration ∧ s.visible test + duration ≤ limit := by
  constructor
  · rintro ⟨_, hd, hs, hl⟩
    exact ⟨hd, Nat.le_trans (Nat.add_le_add_right hs _) hl⟩
  · rintro ⟨hd, hl⟩
    exact ⟨s.visible test, hd, Nat.le_refl _, hl⟩

/-- SOURCE: Abaye recommends the practice of the vatikin. Rabbi Yohanan
describes how they finished Shema exactly at sunrise (9b:13–14). -/
def sunrisePractice (advocate source : Person) (s : Sky) (start duration : Nat) : Prop :=
  advocate = «abaye» ∧ source = «rabbi-yochanan-b-napacha» ∧ start + duration = s.sunrise

theorem sunrise_possible_iff (s : Sky) (test : Test) (duration : Nat) :
    (∃ start, fits s test start duration s.sunrise ∧
      sunrisePractice «abaye» «rabbi-yochanan-b-napacha» s start duration) ↔
      ∃ start, fits s test start duration s.sunrise := by
  constructor
  · rintro ⟨start, h, _⟩
    exact ⟨start, h⟩
  · intro h
    obtain ⟨hd, hl⟩ := (feasible_iff s test duration s.sunrise).mp h
    exact ⟨s.sunrise - duration, ⟨hd, by omega, by omega⟩, rfl, rfl, by omega⟩

theorem both_tests_iff (s : Sky) (duration limit : Nat) :
    (∃ start, ∀ t, fits s t start duration limit) ↔
    0 < duration ∧ max (s.visible .blueWhite) (s.visible .blueLeekGreen) + duration ≤ limit := by
  constructor
  · rintro ⟨start, h⟩
    obtain ⟨hd, hw, hl⟩ := h .blueWhite
    have hg := (h .blueLeekGreen).2.1
    omega
  · rintro ⟨hd, hl⟩
    refine ⟨max (s.visible .blueWhite) (s.visible .blueLeekGreen), fun t => ⟨hd, ?_, hl⟩⟩
    cases t <;> omega

/-- A conditional comparison, with no assumed order of the two thresholds. -/
theorem eliezer_window_inclusion (s : Sky) (test : Test)
    (he : teacher test = some Person.eliezer) :
    (∀ start duration limit, fits s test start duration limit →
      fits s .blueWhite start duration limit) ↔
    s.visible .blueWhite ≤ s.visible .blueLeekGreen := by
  have same : test = .blueLeekGreen := by
    cases test <;> first | rfl | contradiction
  subst test
  constructor
  · intro h
    let first := s.visible .blueLeekGreen
    exact (h first 1 (first + 1) ⟨by decide, Nat.le_refl _, Nat.le_refl _⟩).2.1
  · rintro h _ _ _ ⟨hd, hs, hl⟩
    exact ⟨hd, Nat.le_trans h hs, hl⟩

theorem additional_time_iff (s : Sky) (test : Test) (start duration limit : Nat)
    (h : reportedDeadline s «rav-yehudah-b-yechezkel» «shmuel-(amora)»
      «rabbi-yehoshua-b-hananyah» limit) :
    (fits s test start duration limit ∧ ¬ fits s test start duration s.sunrise) ↔
    (0 < duration ∧ s.visible test ≤ start ∧ s.sunrise < start + duration ∧
      start + duration ≤ 3 * s.clock.ticks) := by
  have := h.2.2.2
  unfold fits
  omega

/-- Berakhot 3b counts two complete daylight hours. Berakhot 9b permits
the third hour itself. The shared tick unit is an explicit assumption. -/
theorem david_one_hour_left (s : Sky) (offset limit : Nat)
    (hd : David.measures «king-david» s.clock .three offset 4)
    (hl : reportedDeadline s «rav-yehudah-b-yechezkel» «shmuel-(amora)»
      «rabbi-yehoshua-b-hananyah» limit) :
    offset < limit ∧ offset + s.clock.ticks = limit := by
  have hr := ((David.royal_offset s.clock offset).2 .three rfl).mp hd
  have he := hl.2.2.2
  have := s.clock.positive
  omega

example : ∃ (s : Sky) (offset limit : Nat), David.measures «king-david» s.clock .three offset 4 ∧
    reportedDeadline s «rav-yehudah-b-yechezkel» «shmuel-(amora)»
      «rabbi-yehoshua-b-hananyah» limit ∧ s.visible .blueWhite ≤ offset :=
  ⟨⟨⟨60, by decide⟩, 45, fun _ => 20⟩, 120, 180,
    ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩

theorem david_duration_iff (s : Sky) (test : Test) (offset duration limit : Nat)
    (hd : David.measures «king-david» s.clock .three offset 4)
    (hl : reportedDeadline s «rav-yehudah-b-yechezkel» «shmuel-(amora)»
      «rabbi-yehoshua-b-hananyah» limit) (ready : s.visible test ≤ offset) :
    fits s test offset duration limit ↔ 0 < duration ∧ duration ≤ s.clock.ticks := by
  have := (david_one_hour_left s offset limit hd hl).2
  unfold fits
  omega

/-- DISPUTE: two transmissions from Mar Ukva via Rav Hisda in 10b:33–35.
Compare a late reading in the cited baraita. The passage gives no new
clock deadline for the blessings. -/
inductive Version | omitLight | retainBlessings
  deriving DecidableEq

structure Blessings where
  before : Nat
  after : Nat
  yotzerOr : Bool

/-- MODELING: the standard pair of opening blessings includes Yotzer Or
(11a:27–11b:1). The counts alone would not imply this. -/
def standard (b : Blessings) : Prop :=
  b.before = 2 ∧ b.after = 1 ∧ b.yotzerOr = true

def report (via authority : Person) (v : Version) (b : Blessings) : Prop :=
  via = «rav-chisda» ∧ authority = «mar-ukva» ∧
  match v with
  | .omitLight => b.yotzerOr = false
  | .retainBlessings => standard b

theorem version_compatible_iff (v : Version) :
    (∃ b, standard b ∧ report «rav-chisda» «mar-ukva» v b) ↔ v = .retainBlessings := by
  constructor
  · rintro ⟨b, ⟨_, _, hy⟩, _, _, hv⟩
    cases v with
    | retainBlessings => rfl
    | omitLight =>
      have hn : b.yotzerOr = false := hv
      rw [hy] at hn
      contradiction
  · rintro rfl
    exact ⟨⟨2, 1, true⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

theorem counts_alone_insufficient :
    ∃ b, b.before = 2 ∧ b.after = 1 ∧ report «rav-chisda» «mar-ukva» .omitLight b :=
  ⟨⟨2, 1, false⟩, rfl, rfl, rfl, rfl, rfl⟩

end Talmud.Morning
