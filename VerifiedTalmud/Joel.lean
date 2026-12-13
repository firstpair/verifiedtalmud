import VerifiedTalmud.Catalog

/-!
# Which interval is measured in the account of Joel?

SOURCE: Taanit 5a:4–6. Rabbi Yitzhak cites Rabbi Yohanan in response
to Rav Nahman. The exceptional year in the days of Joel son of Pethuel
saw rain on Nisan 1 and 5, sowing on 2–4 and the omer on 16.
The narrative gives eleven days of growth.

DISPUTE: Jerusalem Talmud Taanit 1:2:5 (Venice). In the baraita on
future harvests Rabbi Yose gives fifteen days for the grain in Joel's
time. He says the omer was offered from it. No start date is given.
Index the two tannaim in this baraita by their usual unqualified names.

MODELING: Compare elapsed days on a common axis. A shared endpoint is
a test hypothesis. Neither text explicitly explains the other's count.
Joel is the subject of the dating, not the speaker of either calculation.

SOURCE: Jerusalem Talmud Taanit 1:4:1–1:8:1. The public rounds begin
with the decree at the new moon of Kislev. Count only public fasts under
continued nonresponse. The individual fasts on either side are separate.
There is no assumption this calendar was observed in Joel's time.
-/

namespace Talmud.Joel
open Catalog

def growth (report prophet : Person) (start finish : Nat) : Prop :=
  prophet = yoel ∧
    ((report = «rabbi-yochanan-b-napacha» ∧ start + 11 = finish) ∨
     (report = «rabbi-yose-b-chalafta» ∧ start + 15 = finish))

theorem common_finish (b j finish : Nat) :
    (growth «rabbi-yochanan-b-napacha» yoel b finish ∧
     growth «rabbi-yose-b-chalafta» yoel j finish) ↔
    b = j + 4 ∧ j + 15 = finish := by
  simp [growth, «rabbi-yochanan-b-napacha», «rabbi-yose-b-chalafta»]
  omega

theorem two_rains (b j : Nat) :
    (growth «rabbi-yochanan-b-napacha» yoel b 16 ∧
     growth «rabbi-yose-b-chalafta» yoel j 16) ↔ b = 5 ∧ j = 1 := by
  rw [common_finish]
  omega

theorem sowing_window (day : Nat) :
    (2 ≤ day ∧ day ≤ 4) ↔
    ∃ elapsed : Nat, day + elapsed = 16 ∧ 11 < elapsed ∧ elapsed < 15 := by
  constructor
  · intro h
    exact ⟨16 - day, by omega⟩
  · rintro ⟨elapsed, h⟩
    omega

/-- Encode inclusive counting by adding one to the elapsed duration,
equivalently adding one to the endpoint in the defining equation. -/
theorem counting_convention (s f a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : growth «rabbi-yochanan-b-napacha» yoel s (f + a)) :
    ¬ growth «rabbi-yose-b-chalafta» yoel s (f + b) := by
  simp [growth, «rabbi-yochanan-b-napacha», «rabbi-yose-b-chalafta»] at h ⊢
  omega

/-- Measure the two projected durations in days, assigning each
of the modeled months the same positive length. -/
def harvest (teacher : Person) (month grain tree : Nat) : Prop :=
  0 < month ∧
    ((teacher = «rabbi-yehudah-b-ilai» ∧ grain = month ∧ tree = 2 * month) ∨
     (teacher = «rabbi-yose-b-chalafta» ∧ grain = 15 ∧ tree = month))

theorem double_duration (m g t : Nat) (h : harvest «rabbi-yehudah-b-ilai» m g t) :
    t = 2 * g := by
  simp [harvest, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»] at h
  omega

theorem double_iff_thirty (m g t : Nat) (h : harvest «rabbi-yose-b-chalafta» m g t) :
    t = 2 * g ↔ m = 30 := by
  simp [harvest, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»] at h
  omega

theorem both_earlier (m g t g' t' : Nat)
    (h : harvest «rabbi-yehudah-b-ilai» m g t)
    (k : harvest «rabbi-yose-b-chalafta» m g' t') :
    g' < g ∧ t' < t ↔ 15 < m := by
  simp [harvest, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»] at h k
  omega

/-- Counts completed in each successive round at a given prefix.
No later round can begin until the preceding one is complete. -/
def prefixCounts (a b c n : Nat) : Prop :=
  a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 7 ∧ (0 < b → a = 3) ∧ (0 < c → b = 3) ∧
  n = a + b + c

theorem recover_rounds (a b c n : Nat) :
    prefixCounts a b c n ↔
    n ≤ 13 ∧ a = min n 3 ∧ b = min (n - 3) 3 ∧ c = n - 6 := by
  unfold prefixCounts
  omega

theorem last_round_majority (a b c n : Nat) (h : prefixCounts a b c n) :
    a + b < c ↔ n = 13 := by
  unfold prefixCounts at h
  omega

theorem remaining_public_fasts (n : Nat) (hn : n ≤ 13) :
    ∃ a b c, prefixCounts a b c n ∧ (3 - a) + (3 - b) + (7 - c) = 13 - n := by
  refine ⟨min n 3, min (n - 3) 3, n - 6, ?_, ?_⟩
  · exact (recover_rounds ..).mpr ⟨hn, rfl, rfl, rfl⟩
  · omega

end Talmud.Joel
