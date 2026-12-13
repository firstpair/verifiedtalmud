import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 19b:7–8, 20a:2–4. Queen Helene's seven-year term, followed
by another seven or fourteen years. DISPUTE: Which reconstruction fits
Rabbi Yehuda's exact fourteen? The schools are collective positions.
MODELING: Equal-length blocks of t days stand for equal terms. We track
credited duration, without calendrical variation, purification or travel.
The short restart is an alternative application of the cited last-day rule.
-/

namespace Talmud.NazirAbroad
open Catalog

inductive Account where
  | hillelClean | hillelFull | shammaiFull | shammaiShort
  deriving DecidableEq
open Account

def duration (t : Nat) : Account → Nat
  | hillelClean => t + t
  | hillelFull => t + t + t
  | shammaiFull => t + 30 + t
  | shammaiShort => t + 30 + 30

def fits (reporter subject : Person) (t : Nat) (a : Account) : Prop :=
  reporter = «rabbi-yehudah-b-ilai» ∧ subject = «queen-helena» ∧ duration t a = 2*t

def lastDay (teacher : Person) (restart : Nat) : Prop :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∧ restart = 30

theorem full_restart_excess (t : Nat) :
    duration t shammaiFull = duration t hillelClean + 30 ∧
    ¬ fits «rabbi-yehudah-b-ilai» «queen-helena» t shammaiFull := by
  simp [fits, duration]
  omega

theorem short_restart_boundary (t r : Nat) (h : lastDay «rabbi-eliezer-b-hyrcanus» r) :
    (t + 30 + r = 2*t ↔ t = 60) ∧ (t + 30 + r < 2*t ↔ t > 60) := by
  unfold lastDay at h
  omega

theorem long_term_unique (t : Nat) (long : 60 < t) (a : Account) :
    fits «rabbi-yehudah-b-ilai» «queen-helena» t a ↔ a = hillelClean := by
  cases a <;> simp [fits, duration] <;> omega

theorem sixty_day_ambiguity (a : Account) :
    fits «rabbi-yehudah-b-ilai» «queen-helena» 60 a ↔
    a = hillelClean ∨ a = shammaiShort := by
  cases a <;> simp [fits, duration]

theorem three_term_account (t : Nat) (long : 30 < t) (a : Account) :
    duration t a = 3*t ↔ a = hillelFull := by
  cases a <;> simp [duration] <;> omega

theorem short_term_collision (t : Nat) :
    duration t hillelFull = duration t shammaiFull ↔ t = 30 := by
  simp [duration]

/-- Sensitivity of an exact report to an allowed error, in either direction. -/
def near (t e : Nat) (a : Account) : Prop :=
  duration t a ≤ 2*t + e ∧ 2*t ≤ duration t a + e

theorem robust_identification (t e : Nat) (long : 60 < t) :
    (∀ a, near t e a ↔ a = hillelClean) ↔ e < 30 ∧ e + 60 < t := by
  constructor
  · intro h
    have h₁ := h shammaiFull
    have h₂ := h shammaiShort
    simp [near, duration] at h₁ h₂
    omega
  · intro h a
    cases a <;> simp [near, duration] <;> omega

/-- SOURCE: 20a:5–6, a distinct dispute over conflicting totals.
MODELING: Extend two and five to positive nested counts, not explicit
enumerations. A single pair contrasts with two complete pairs. -/
def reportedCount (reporter : Person) (twoPairs shammai : Bool) (x y n : Nat) : Prop :=
  reporter = «rabbi-yishmael-b-yohanan-b-berokah» ∧
  n = if twoPairs = false ∧ shammai = true ∧ x ≠ y then 0 else min x y

theorem common_floor (x y n : Nat) (s : Bool) :
    reportedCount «rabbi-yishmael-b-yohanan-b-berokah» true s x y n ↔
    (n ≤ x ∧ n ≤ y ∧ ∀ m : Nat, m ≤ x → m ≤ y → m ≤ n) := by
  simp [reportedCount]
  constructor
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    intros
    omega
  · rintro ⟨_, _, h⟩
    have := h (min x y) (by omega) (by omega)
    omega

theorem divergence (x y n m : Nat) (hx : 0 < x) (hy : 0 < y) (two : Bool)
    (a : reportedCount «rabbi-yishmael-b-yohanan-b-berokah» two true x y n)
    (b : reportedCount «rabbi-yishmael-b-yohanan-b-berokah» two false x y m) :
    n ≠ m ↔ two = false ∧ x ≠ y := by
  cases two <;> simp [reportedCount] at a b ⊢ <;> (try split at a) <;> omega

end Talmud.NazirAbroad
