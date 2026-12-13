import VerifiedTalmud.Catalog

namespace Talmud.HouseholdWork
open Catalog

/- SOURCE: Jerusalem Ketubot 5:6:1,5. Compare the explicit releases
under the successive numbers of domestic servants with Samuel's
capacity reading and the examples at a hundred. The Hebrew also lists
cooking (omitted in the English), but supplies no clear separate number
for it. Exclude it from the six-task calculation.
MODELING: The three increments accumulate. Capacity means the number
she could have brought, assumed at least the number actually brought.
This is an analysis of the cited historical rules. -/

inductive Task where | grind | bake | wash | nurse | bed | wool

def threshold : Task → Nat
  | .grind | .bake | .wash => 1
  | .nurse => 2
  | .bed | .wool => 3

def released (n : Nat) (t : Task) := threshold t ≤ n

def eligible (speaker : Person) (capacity : Nat) (t : Task) :=
  speaker = «rabbi-shmuel-b-yitzhak» ∧ released capacity t

theorem changedDuty (a c : Nat) (t : Task) :
    (eligible «rabbi-shmuel-b-yitzhak» c t ∧ ¬ released a t) ↔
    a < threshold t ∧ threshold t ≤ c := by
  simp [eligible,released,and_comm]

theorem sameSchedule (a c : Nat) :
    (∀ t, released a t ↔ eligible «rabbi-shmuel-b-yitzhak» c t) ↔ min a 3 = min c 3 := by
  simp only [eligible,released,eq_self,true_and]
  constructor
  · intro h
    have x := h .grind
    have y := h .nurse
    have z := h .wool
    simp only [threshold] at *
    omega
  · intro h t
    cases t <;> simp only [threshold] <;> omega

theorem affected (a c : Nat) (bound : a ≤ c) :
    (∃ t, eligible «rabbi-shmuel-b-yitzhak» c t ∧ ¬ released a t) ↔ a < c ∧ a < 3 := by
  simp only [changedDuty]
  constructor
  · rintro ⟨t,h⟩
    cases t <;> simp only [threshold] at h <;> omega
  · intro h
    by_cases ha : a = 0
    · exact ⟨.wash, by simp only [threshold]; omega⟩
    by_cases hb : a = 1
    · exact ⟨.nurse, by simp only [threshold]; omega⟩
    exact ⟨.bed, by simp only [threshold]; omega⟩

-- Neither example at one hundred entails that the remaining tasks
-- of the other speaker's example are compulsory.
structure Work where
  spins : Prop
  personal : Prop

def atHundred (p : Person) (w : Work) :=
  (p = Person.eliezer ∧ w.spins) ∨ (p = «rav-huna» ∧ w.personal)

theorem woolConflict (w : Work) (h : atHundred Person.eliezer w) :
    released 100 .wool ∧ w.spins := by
  simp [atHundred, Person.eliezer, «rav-huna»] at h
  exact ⟨by simp [released,threshold],h⟩

theorem independent (s p : Prop) :
    ∃ w, (atHundred Person.eliezer w ↔ s) ∧ (atHundred «rav-huna» w ↔ p) := by
  exact ⟨⟨s,p⟩,by simp [atHundred, Person.eliezer, «rav-huna»]⟩

-- The text tests two possible reasons for the personal duties.
theorem discriminate (w : Work) (h : atHundred «rav-huna» w)
    (substitute : Prop) :
    (¬ (w.personal ↔ ¬ substitute)) ↔ substitute := by
  simp [atHundred, Person.eliezer, «rav-huna»] at h
  simp [h]

end Talmud.HouseholdWork
