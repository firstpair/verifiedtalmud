import VerifiedTalmud.Catalog

/-!
# Chagigah. Counting days and testing eligibility

SOURCE: Bavli 9a:12–13 and 17a:5–8, Jerusalem Talmud 1:1:9 and 1:6:1–2.
MODELING: A festival window includes day one. It permits one outstanding
obligation to be fulfilled. We distinguish calendar length, days remaining
after removing Shabbat, and personal eligibility. Each test holds the
other conditions fixed. An eligible day need not itself be a day on
which the offering can actually be brought.
-/

namespace Talmud.Chagigah
open Catalog

def window (last day : Nat) : Prop := 1 ≤ day ∧ day ≤ last

/-- The smaller of two proposed windows contains precisely the days
guaranteed under both comparisons (17a:8). -/
theorem common_days (a b d : Nat) :
    window (min a b) d ↔ window a d ∧ window b d := by
  unfold window
  omega

theorem longest_common_window (a b n : Nat) :
    (∀ d, window n d → window a d ∧ window b d) ↔ n ≤ min a b := by
  unfold window
  constructor
  · intro h
    specialize h n
    omega
  · intro h d hd
    omega

def shavuot (reporter teacher : Person) (length : Nat) : Prop :=
  reporter = «rabbi-elazar-b-pedat» ∧ teacher = «rabbi-oshaya» ∧ length = 7

theorem shavuot_comparison (n : Nat)
    (h : shavuot «rabbi-elazar-b-pedat» «rabbi-oshaya» n) (d : Nat) :
    (window n d ↔ window 7 d ∧ window 8 d) ∧
    ((window 8 d ∧ ¬ window n d) ↔ d = 8) := by
  rw [h.2.2]
  unfold window
  omega

/-! ## The Jerusalem objection to subtracting one Shabbat

Index the first Shabbat by its distance from day one, from zero to six.
Count a day exactly when its own zero-based index is different modulo 7.
No assumption about the weekday on which the festival starts.
-/

def available (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => available offset n + if n % 7 = offset then 0 else 1

theorem week_six (offset : Nat) (h : offset < 7) : available offset 7 = 6 := by
  have : offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨
      offset = 4 ∨ offset = 5 ∨ offset = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem extra_week (offset n : Nat) (h : offset < 7) :
    available offset (n + 7) = available offset n + 6 := by
  induction n with
  | zero => exact week_six offset h
  | succ n ih =>
    rw [Nat.succ_add, available, ih, available]
    have : (n + 7) % 7 = n % 7 := by omega
    rw [this]
    omega

theorem eight_days (offset : Nat) (h : offset < 7) :
    available offset 8 = if offset = 0 then 6 else 7 := by
  rw [available, week_six offset h]
  simp [eq_comm]
  split <;> rfl

/-- Initial calculation transmitted by Yehuda bar Safra. The passage
closes by distinguishing independent knowledge of the Sabbath rule. -/
def subtraction (reporter teacher : Person) (count : Nat) : Prop :=
  reporter = «jehudah-b-safra» ∧ teacher = «rabbi-oshaya» ∧ count = 7

theorem subtraction_exact (offset count : Nat) (ho : offset < 7)
    (h : subtraction «jehudah-b-safra» «rabbi-oshaya» count) :
    available offset 8 = count ↔ offset ≠ 0 := by
  rw [eight_days offset ho, h.2.2]
  split <;> omega

/-- Rabbi Yohanan, Rav Safra's brother, offers two challenges. -/
def challenged (speaker : Person) (offset length : Nat) : Prop :=
  speaker = «rebbi-johanan-the-brother-of-rav-safra» ∧
    (length = 7 ∨ (length = 8 ∧ offset = 0))

theorem two_challenges (offset length : Nat) (ho : offset < 7)
    (h : challenged «rebbi-johanan-the-brother-of-rav-safra» offset length) :
    available offset length = 6 := by
  rcases h.2 with rfl | ⟨rfl, rfl⟩
  · exact week_six offset ho
  · decide

theorem last_day_gain (offset : Nat) (ho : offset < 7) :
    window 8 8 ∧ (available offset 7 < available offset 8 ↔ offset ≠ 0) := by
  rw [week_six offset ho, eight_days offset ho]
  refine ⟨by unfold window; decide, ?_⟩
  split <;> omega

/-! ## First-day fitness in the Bavli

DISPUTE: Assume a single outstanding offering. The predicate fit
records the person's capacity on each day. This abstracts the case
of recovery, without extending it to laws of ritual impurity.
-/

def eligible (speaker : Person) (fit : Nat → Prop) (last d : Nat) : Prop :=
  window last d ∧ fit d ∧
    (speaker = «rabbi-oshaya» ∨ (speaker = «rabbi-yochanan-b-napacha» ∧ fit 1))

theorem recovery_difference (fit : Nat → Prop) (last d : Nat) :
    (eligible «rabbi-oshaya» fit last d ∧
     ¬ eligible «rabbi-yochanan-b-napacha» fit last d) ↔
    window last d ∧ fit d ∧ ¬ fit 1 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-oshaya» := by decide
  simp [eligible, ne]
  grind

theorem agreement_over_window (fit : Nat → Prop) (last : Nat) :
    (∀ d, eligible «rabbi-yochanan-b-napacha» fit last d ↔
      eligible «rabbi-oshaya» fit last d) ↔
    fit 1 ∨ ∀ d, window last d → ¬ fit d := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-oshaya» := by decide
  simp [eligible, ne]
  grind

def exampleOf (speaker : Person) (fit : Nat → Prop) : Prop :=
  speaker = «rav-zera» ∧ ¬ fit 1 ∧ fit 2

theorem zeira_case (fit : Nat → Prop) (h : exampleOf «rav-zera» fit)
    (last : Nat) (room : 2 ≤ last) :
    eligible «rabbi-oshaya» fit last 2 ∧
    ¬ eligible «rabbi-yochanan-b-napacha» fit last 2 := by
  exact (recovery_difference fit last 2).2 ⟨⟨by decide, room⟩, h.2.2, h.2.1⟩

/-! ## Jerusalem Talmud 1:1:9

Separate case: conversion after the first day. These are the answers
reported in this passage. Its subsequent question about impurity is
outside the model. The catalog identification of Hizkiyah is provisional.
-/

def conversion (speaker : Person) (day : Nat) : Prop :=
  window 7 day ∧ (speaker = «rabbi-yochanan-b-napacha» ∨
    speaker = «rabbi-oshaya» ∨ (speaker = «hizkiyah-b-hiyya» ∧ day = 1))

theorem later_conversion (day : Nat) (h : 1 < day) (last : day ≤ 7) :
    conversion «rabbi-yochanan-b-napacha» day ∧
    conversion «rabbi-oshaya» day ∧ ¬ conversion «hizkiyah-b-hiyya» day := by
  have n : «hizkiyah-b-hiyya» ≠ «rabbi-yochanan-b-napacha» := by decide
  have m : «hizkiyah-b-hiyya» ≠ «rabbi-oshaya» := by decide
  simp [conversion, window, n, m]
  omega

theorem cases_distinct (fit : Nat → Prop) (h : exampleOf «rav-zera» fit) :
    conversion «rabbi-yochanan-b-napacha» 2 ∧
    ¬ eligible «rabbi-yochanan-b-napacha» fit 7 2 := by
  exact ⟨(later_conversion 2 (by decide) (by decide)).1, (zeira_case fit h 7 (by decide)).2⟩

/-! ## Exposition and outlines, Bavli 11b:16–17 and 13a:5

Count listeners only. Rav Ashi's restriction concerns the concealed
details of forbidden relations. Rabbi Zeira's two versions apply to
giving outlines of the Chariot to a single listener, a separate question.
-/

def ashLimit (speaker : Person) (listeners : Nat) : Prop :=
  speaker = «rav-ashi» ∧ listeners < 3

theorem side_conversation (listeners : Nat) (present : 0 < listeners) :
    ashLimit «rav-ashi» listeners ↔ listeners - 1 < 2 := by
  simp [ashLimit]
  omega

inductive Version where
  | either | both

def outline (speaker : Person) (v : Version) (president concerned : Prop) : Prop :=
  speaker = «rav-zera» ∧ match v with
    | .either => president ∨ concerned
    | .both => president ∧ concerned

theorem outline_difference (president concerned : Prop) :
    (outline «rav-zera» .either president concerned ∧
     ¬ outline «rav-zera» .both president concerned) ↔
    (president ∧ ¬ concerned) ∨ (concerned ∧ ¬ president) := by
  simp [outline]
  grind

theorem outline_inclusion (president concerned : Prop) :
    outline «rav-zera» .both president concerned →
    outline «rav-zera» .either president concerned := by
  simp [outline]
  grind

end Talmud.Chagigah
