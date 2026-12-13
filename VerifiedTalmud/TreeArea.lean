import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 26b:8–11, 27a:1–7 and 27b:1–2,9–11.
MODEL: Distances in sixths of a cubit and areas in thirty-sixths of
a square cubit. Use the sugya's three-quarter disk approximation.
This is arithmetic of the proposed comparison, not a botanical model.
Separate the different reports of Rabbi Yohanan.
-/

namespace Talmud.TreeArea
open Catalog

def field := 2500 * 36
def square (r : Nat) := 4*(r*r)
def disk (r : Nat) := 3*(r*r)

def estimate (sage : Person) (r : Nat) : Prop :=
  sage = «ulla» ∧ r = 16*6

theorem quarterRemoved (r : Nat) : 4 * disk r = 3 * square r ∧
    square r - disk r = r*r := by
  unfold disk square
  omega

theorem twoComparisons (r : Nat) (h : estimate «ulla» r) :
    10 * disk r > field ∧ 3 * square r > field ∧ 3 * disk r < field := by
  rw [h.2]
  decide

theorem exactArea (r : Nat) (h : estimate «ulla» r) :
    square r = 1024*36 ∧ disk r = 768*36 ∧
    field - 3*disk r = 196*36 := by
  rw [h.2]
  decide

theorem uniqueRadius (r : Nat) : 3*disk r = field ↔ r = 100 := by
  constructor
  · intro h
    unfold disk field at h
    by_cases small : r ≤ 99
    · have := Nat.mul_le_mul small small
      omega
    · by_cases large : 101 ≤ r
      · have := Nat.mul_le_mul large large
        omega
      · omega
  · rintro rfl
    decide

theorem halfCubit (r : Nat) (h : estimate «ulla» r) :
    3*disk (r + 3) < field ∧ 3*disk (r+4) = field ∧
    field - 3*disk (r+3) = 1791 := by
  rw [h.2]
  decide

def closeTo (sage : Person) (d : Nat) : Prop :=
  sage = «ulla» ∧ d < 16*6

theorem disputedStrip (d r : Nat) (h : 3*disk r = field) :
    (d < r ∧ ¬ closeTo «ulla» d) ↔ 96 ≤ d ∧ d < 100 := by
  rw [(uniqueRadius r).mp h]
  simp [closeTo]
  omega

/-- Abaye distinguishes the range of depletion from the separate
    twenty-five-cubit cistern spacing. -/
def cisternGap (reader : Person) (d : Nat) : Prop :=
  reader = «abaye» ∧ d < 25*6

theorem differentDistances (d : Nat) :
    (cisternGap «abaye» d ∧ ¬ closeTo «ulla» d) ↔ 16*6 ≤ d ∧ d < 25*6 := by
  simp [cisternGap, closeTo]
  omega

/-- Compare testimony about the boundary case only, with no extension
    to distances on which a report is silent. -/
def tradition (reporter sage : Person) (d : Nat) (bring : Bool) : Prop :=
  sage = «rabbi-yochanan-b-napacha» ∧ d < 96 ∧
  ((reporter = «rav-dimi» ∧ bring = false) ∨ (reporter = «ravin» ∧ bring = true))

theorem reportsDiverge (d : Nat) :
    (∃ b c, tradition «rav-dimi» «rabbi-yochanan-b-napacha» d b ∧
      tradition «ravin» «rabbi-yochanan-b-napacha» d c ∧ b ≠ c) ↔
    closeTo «ulla» d := by
  constructor
  · rintro ⟨_,_,⟨_,hd,_⟩,_⟩
    exact ⟨rfl,hd⟩
  · intro h
    exact ⟨false,true, ⟨rfl,h.2,Or.inl ⟨rfl,rfl⟩⟩,
      ⟨rfl,h.2,Or.inr ⟨rfl,rfl⟩⟩,by decide⟩

theorem sourceMatters (d : Nat) (h : closeTo «ulla» d) (f : Nat → Bool) :
    ¬ (tradition «rav-dimi» «rabbi-yochanan-b-napacha» d (f d) ∧
       tradition «ravin» «rabbi-yochanan-b-napacha» d (f d)) ∧
    tradition «ravin» «rabbi-yochanan-b-napacha» d true := by
  refine ⟨?_,rfl,h.2,Or.inr ⟨rfl,rfl⟩⟩
  simp [tradition, «rav-dimi», «ravin», show d < 96 from h.2]

end Talmud.TreeArea
