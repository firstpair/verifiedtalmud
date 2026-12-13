import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 82a:1–7.
MODEL: Read the age numerals as textual data for the longer training
window. Compare designations in the passage without giving guidance about
fasting or interpreting the case of an individual child.
-/

namespace Talmud.TrainingYears
open Catalog

inductive Label where | hours | completion | majority
  deriving DecidableEq

/-- Ages are restricted to those expressly listed, including the terminal year. -/
def sequenceAt (endYear age : Nat) (label : Label) : Prop :=
  (label = .hours ∧ (age + 4 = endYear ∨ age + 3 = endYear)) ∨
  (label = .completion ∧ (age + 2 = endYear ∨ age + 1 = endYear)) ∨
  (label = .majority ∧ age = endYear)

def listed (sage : Person) (age : Nat) (label : Label) : Prop :=
  (sage = «rav-huna» ∧ sequenceAt 12 age label) ∨
  (sage = «rav-nachman-b-yaakov» ∧ sequenceAt 13 age label) ∨
  (sage = «rabbi-yochanan-b-napacha» ∧
    ((label = .hours ∧ (age = 10 ∨ age = 11)) ∨ (label = .majority ∧ age = 12)))

theorem shift (a : Nat) (l : Label) :
    listed «rav-huna» a l ↔ listed «rav-nachman-b-yaakov» (a+1) l := by
  cases l <;> simp [listed, sequenceAt, «rav-huna», «rav-nachman-b-yaakov»,
    «rabbi-yochanan-b-napacha»] <;> omega

theorem commonLabel (a : Nat) (l : Label) :
    (listed «rav-huna» a l ∧ listed «rabbi-yochanan-b-napacha» a l) ↔
    a = 12 ∧ l = .majority := by
  cases l <;> simp [listed, sequenceAt, «rav-huna», «rav-nachman-b-yaakov»,
    «rabbi-yochanan-b-napacha»] <;> omega

theorem relabel (a : Nat) :
    listed «rav-huna» a .completion ↔ listed «rabbi-yochanan-b-napacha» a .hours := by
  simp [listed, sequenceAt, «rav-huna», «rav-nachman-b-yaakov», «rabbi-yochanan-b-napacha»]

def spanYears (sage : Person) (longer : Bool) (years : Nat) : Prop :=
  sage = «rav-chisda» ∧ years = if longer then 2 else 1

def adjacent (reporter : Person) (years age endYear : Nat) : Prop :=
  reporter = «rabbah-bar-shmuel» ∧ age < endYear ∧ endYear ≤ age + years

theorem exactlyOneExtra (s l a e : Nat) (hs : spanYears «rav-chisda» false s)
    (hl : spanYears «rav-chisda» true l) :
    (adjacent «rabbah-bar-shmuel» l a e ∧ ¬ adjacent «rabbah-bar-shmuel» s a e) ↔
    a + 2 = e := by
  simp [spanYears, adjacent] at *
  omega

theorem bothReadings (a : Nat) :
    adjacent «rabbah-bar-shmuel» 2 a 12 ↔
    listed «rav-huna» a .completion ∧ listed «rabbi-yochanan-b-napacha» a .hours := by
  simp [adjacent, listed, sequenceAt, «rav-huna», «rav-nachman-b-yaakov»,
    «rabbi-yochanan-b-napacha»]
  omega

abbrev training (interpreter : Person) (l : Label) : Prop :=
  interpreter = «rava-bar-ulla» ∧ (l = .hours ∨ l = .completion)

theorem twoSenses (a : Nat) :
    (∃ l k, listed «rav-huna» a l ∧ listed «rabbi-yochanan-b-napacha» a k ∧
    training «rava-bar-ulla» l ∧ training «rava-bar-ulla» k ∧ l ≠ k) ↔
    a = 10 ∨ a = 11 := by
  constructor
  · rintro ⟨l,k,h,g,_,t,_⟩
    obtain ⟨_, rfl | rfl⟩ := t
    · simpa [listed, «rav-huna», «rav-nachman-b-yaakov», «rabbi-yochanan-b-napacha»] using g
    · simp [listed, «rav-huna», «rav-nachman-b-yaakov», «rabbi-yochanan-b-napacha»] at g
  · intro h
    have hh := (bothReadings a).mp (by simp [adjacent]; omega)
    exact ⟨.completion,.hours,hh.1,hh.2,by decide,by decide,by decide⟩

theorem broadInterval (a : Nat) :
    (∃ l, listed «rav-huna» a l ∧ training «rava-bar-ulla» l) ↔
    8 ≤ a ∧ a < 12 := by
  constructor
  · rintro ⟨l,h,_,rfl | rfl⟩ <;>
      simp [listed, sequenceAt, «rav-huna», «rav-nachman-b-yaakov»,
        «rabbi-yochanan-b-napacha»] at h <;> omega
  · rintro h
    by_cases ha : a < 10
    · exact ⟨.hours, Or.inl ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩, by decide⟩
    · exact ⟨.completion, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩, by decide⟩

end Talmud.TrainingYears
