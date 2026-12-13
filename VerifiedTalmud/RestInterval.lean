import VerifiedTalmud.Catalog

/-!
# A full interval or a night followed by its day?

SOURCE: Jerusalem Talmud Niddah 4:4 (Venice, Mishnah only), parallel to
Mishnah Niddah 4:4. Rabbi Eliezer says me'et le'et. Rabbi Yehoshua
requires night and day in the order illustrated by Shabbat.

MODELING: test only whether an interval of respite contains the required
time. All other antecedents are held fixed. A day has d equal ticks, with
offset 0 at nightfall. This is independent of civil clock hours. The
interval is half-open. We do not model the other conditions or infer
anything about physiology or clinical practice.
-/
namespace Talmud.RestInterval
open Catalog

structure Start where
  d : Nat
  offset : Nat
  valid : offset < d

/-- Delay to the first nightfall on or after the start. -/
def waitTicks (s : Start) : Nat :=
  if s.offset = 0 then 0 else s.d - s.offset

def fits (p : Person) (s : Start) (duration : Nat) : Prop :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ s.d ≤ duration) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ waitTicks s + s.d ≤ duration)

private theorem distinct :
    «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide

theorem contained (s : Start) (n : Nat) :
    fits «rabbi-yehoshua-b-hananyah» s n → fits «rabbi-eliezer-b-hyrcanus» s n := by
  simp [fits, distinct, Ne.symm distinct]
  omega

theorem exact_day (s : Start) :
    fits «rabbi-eliezer-b-hyrcanus» s s.d ∧
    (fits «rabbi-yehoshua-b-hananyah» s s.d ↔ s.offset = 0) := by
  have h := s.valid
  simp [fits, distinct, Ne.symm distinct, waitTicks]
  split <;> omega

theorem gap (s : Start) (n : Nat) :
    (fits «rabbi-eliezer-b-hyrcanus» s n ∧ ¬fits «rabbi-yehoshua-b-hananyah» s n) ↔
    s.offset ≠ 0 ∧ s.d ≤ n ∧ n + s.offset < 2*s.d := by
  have h := s.valid
  simp [fits, distinct, Ne.symm distinct, waitTicks]
  split <;> omega

/-- Uniform bound, including a witness for sharpness at every resolution.
The worst start in discrete ticks is one tick after nightfall. -/
theorem uniform_bound (d n : Nat) (hd : 0 < d) :
    (∀ s : Start, s.d = d → fits «rabbi-yehoshua-b-hananyah» s n) ↔ 2*d ≤ n+1 := by
  simp only [fits, Ne.symm distinct, false_and, false_or, true_and]
  constructor
  · intro all
    by_cases h : d = 1
    · have bound := all ⟨d,0,hd⟩ rfl
      simp [waitTicks] at bound
      omega
    · have bound := all ⟨d,1,by omega⟩ rfl
      simp [waitTicks] at bound
      omega
  · intro hn s heq
    have h := s.valid
    unfold waitTicks
    split <;> omega

theorem agreement_all_lengths (s : Start) :
    (∀ n, fits «rabbi-eliezer-b-hyrcanus» s n ↔ fits «rabbi-yehoshua-b-hananyah» s n)
      ↔ s.offset = 0 := by
  constructor
  · intro h
    exact (exact_day s).2.mp ((h s.d).mp (exact_day s).1)
  · intro h n
    simp [fits, distinct, Ne.symm distinct, waitTicks, h]

end Talmud.RestInterval
