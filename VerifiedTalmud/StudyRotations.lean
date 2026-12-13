import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 5:7:3. The monthly schedules are inferences from scriptural
examples as read in notes 178–179, not conversions of thirty days into a month.
MODEL: one complete cycle includes one away month and the corresponding
home months. Ignore leftover months in counting complete cycles.
-/

namespace Talmud.StudyRotations
open Catalog

def fits (source : Person) (cycles months : Nat) :=
  (source = «rabbi-yonatan» ∧ 3*cycles ≤ months) ∨
  (source = «rav» ∧ 2*cycles ≤ months)

theorem selective (c m : Nat) :
    (fits «rav» c m ∧ ¬ fits «rabbi-yonatan» c m) ↔ 2*c ≤ m ∧ m < 3*c := by
  simp [fits, «rabbi-yonatan», «rav»]

def maximum (source : Person) (months cycles : Nat) :=
  fits source cycles months ∧ ¬fits source (cycles+1) months

theorem exactMaxima (m a b : Nat) :
    (maximum «rabbi-yonatan» m a ∧ maximum «rav» m b) ↔
    a = m/3 ∧ b = m/2 := by
  simp [maximum, fits, «rabbi-yonatan», «rav»]
  omega

theorem equalCapacity (m : Nat) :
    (∃ n, maximum «rabbi-yonatan» m n ∧ maximum «rav» m n) ↔
      m = 0 ∨ m = 1 ∨ m = 3 := by
  simp only [exactMaxima]
  constructor
  · rintro ⟨n, _, _⟩
    omega
  · intro h
    exact ⟨m/3, rfl, by omega⟩

theorem sixMore (m a b : Nat)
    (h : maximum «rabbi-yonatan» m a ∧ maximum «rav» m b) :
    maximum «rabbi-yonatan» (m+6) (a+2) ∧ maximum «rav» (m+6) (b+3) ∧
    (b+3)-(a+2) = (b-a)+1 := by
  simp [maximum, fits, «rabbi-yonatan», «rav»] at *
  omega

def levy (teacher : Person) (away home : Nat) :=
  teacher = «rabbi-avin-(ravin)» ∧ home = 2 * away

theorem steadyRotation (available : Nat) :
    (∃ home, levy «rabbi-avin-(ravin)» 10000 home ∧ 10000 + home ≤ available) ↔
    30000 ≤ available := by
  simp [levy]

end Talmud.StudyRotations
