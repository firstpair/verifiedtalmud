import VerifiedTalmud.Catalog

namespace Talmud.Weaving
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Shabbat 13:1:1–3. Model ordinary weaving
of sufficient width, away from special borders and completion.
The local answer counts one thread added to two. -/
def reaches (p : Option Person) (prior added : Nat) : Prop :=
  match p with
  | some teacher => teacher = «rabbi-eliezer-b-hyrcanus» ∧
      0 < added ∧ 3 ≤ prior + added
  | none => 2 ≤ added

/-- The smallest positive addition giving a stable weave. -/
def minimum (speaker : Person) (prior : Nat) : Nat :=
  if speaker = «rebbi-ulla» then max 1 (3 - prior) else 0

theorem stable_minimum (a n : Nat) :
    reaches (some «rabbi-eliezer-b-hyrcanus») a n ↔ minimum «rebbi-ulla» a ≤ n := by
  simp [reaches, minimum]
  omega

theorem earlier_start (a b n : Nat) :
    (reaches (some «rabbi-eliezer-b-hyrcanus») b n ∧
     ¬ reaches (some «rabbi-eliezer-b-hyrcanus») a n) ↔
    a < b ∧ 0 < n ∧ a + n < 3 ∧ 3 ≤ b + n := by
  simp [reaches]
  omega

theorem disagreement (a n : Nat) :
    (reaches (some «rabbi-eliezer-b-hyrcanus») a n ∧ ¬ reaches none a n ↔
      2 ≤ a ∧ n = 1) ∧
    (reaches none a n ∧ ¬ reaches (some «rabbi-eliezer-b-hyrcanus») a n ↔
      a = 0 ∧ n = 2) := by
  simp [reaches]
  omega

theorem agreement_for_all (a : Nat) :
    (∀ n, reaches (some «rabbi-eliezer-b-hyrcanus») a n ↔ reaches none a n) ↔
    a = 1 := by
  simp [reaches]
  constructor
  · intro h
    have h₁ := h 1
    have h₂ := h 2
    omega
  · intro h n
    omega

/-- SOURCE: Jerusalem 13:1:4. Hold the first act on a weekday,
the second on Shabbat. The weaving comparison uses the same count. -/
inductive Work where
  | letter | thread

def crossDay (p : Person) : Work → Prop
  | .letter => p = «rabbi-eliezer-b-hyrcanus»
  | .thread => reaches (some p) 1 1

theorem timing_alone_insufficient :
    (¬ ∃ f : Prop, ∀ work, crossDay «rabbi-eliezer-b-hyrcanus» work ↔ f) ∧
    (∀ work, ¬ crossDay «rabbi-yehoshua-b-hananyah» work) := by
  constructor
  · rintro ⟨f,h⟩
    have bad := (h .thread).mpr ((h .letter).mp rfl)
    simp [crossDay, reaches] at bad
  · intro work
    cases work <;> simp [crossDay, reaches, «rabbi-yehoshua-b-hananyah», «rabbi-eliezer-b-hyrcanus»]

/-! DISPUTE: Shabbat 105a. Two anonymous reconciliations of the
Mishnah with Rabbi Yitzhak's teaching about starting a weave. -/
inductive Basis where
  | stable | visible

inductive Thread where
  | thick | thin

def twoEnough : Basis → Thread → Bool
  | .stable, .thin | .visible, .thick => true
  | _, _ => false

def start (reporter authority : Person) (b : Basis) (t : Thread) (n : Nat) : Prop :=
  reporter = «rabbi-yitzhak» ∧ authority = «rabbi-eliezer-b-hyrcanus» ∧
  (if twoEnough b t then 2 else 3) ≤ n

theorem robust_count (t : Thread) (n : Nat) :
    (∀ b, start «rabbi-yitzhak» «rabbi-eliezer-b-hyrcanus» b t n) ↔ 3 ≤ n := by
  constructor
  · intro h
    have s := h .stable
    have v := h .visible
    cases t <;> simp [start,twoEnough] at s v <;> omega
  · intro h b
    cases t <;> cases b <;> simp [start,twoEnough] <;> omega

theorem distinguish_readings (t : Thread) (n : Nat) :
    (start «rabbi-yitzhak» «rabbi-eliezer-b-hyrcanus» .stable t n ↔
     start «rabbi-yitzhak» «rabbi-eliezer-b-hyrcanus» .visible t n) ↔ n ≠ 2 := by
  cases t <;> simp [start,twoEnough] <;> omega

theorem infer_other_thread (b : Basis) (t u : Thread) (diff : t ≠ u) (n : Nat)
    (accepted : start «rabbi-yitzhak» «rabbi-eliezer-b-hyrcanus» b t 2) :
    start «rabbi-yitzhak» «rabbi-eliezer-b-hyrcanus» b u n ↔ 3 ≤ n := by
  cases b <;> cases t <;> cases u <;> simp_all [start,twoEnough]

/-- SOURCE: Bavli 104b:8. Rav Ashi's possible reconciliation with
the Sages. Completion may be a distinct ground for liability. -/
def includingFinish (p : Person) (n remaining : Nat) : Prop :=
  reaches none 0 n ∨ (p = «rav-ashi» ∧ n = remaining ∧ 0 < remaining)

theorem completion_exception (n remaining : Nat) :
    (includingFinish «rav-ashi» n remaining ∧ ¬ reaches none 0 n) ↔
      n = 1 ∧ remaining = 1 := by
  simp [includingFinish,reaches]
  omega

end Talmud.Weaving
