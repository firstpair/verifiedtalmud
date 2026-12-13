import VerifiedTalmud.Catalog
/-! Shabbat 69b:4–7. MODEL: number from zero. Keep the day the
traveler loses track separate from the known date of departure.
Residues mark possible Sabbaths, not calendar predictions. -/
namespace Talmud.WanderingWeek
open Catalog

def marks (sage : Person) (d : Nat) :=
  (sage = «rav-huna» ∧ d%7 = 6) ∨ (sage = «rav-hiyya-b-rav» ∧ d%7 = 0)

theorem protocols (d : Nat) :
    (marks «rav-huna» d ↔ d%7 = 6) ∧ (marks «rav-hiyya-b-rav» d ↔ d%7 = 0) := by
  simp [marks,show «rav-huna» ≠ «rav-hiyya-b-rav» by decide,
    show «rav-hiyya-b-rav» ≠ «rav-huna» by decide]

theorem independent_starts (d : Nat) : ¬ (marks «rav-huna» d ∧ marks «rav-hiyya-b-rav» d) := by
  rw [(protocols d).1,(protocols d).2]; omega

theorem adjacent (d : Nat) : marks «rav-huna» d ↔ marks «rav-hiyya-b-rav» (d+1) := by
  rw [(protocols d).1,(protocols _).2]; omega

theorem explicit_order (p : Person) :
    (∀ n, marks p n ↔ n%7 = 6) ↔ p = «rav-huna» := by
  constructor
  · intro h
    have e := (h 6).mpr rfl
    simpa [marks] using e
  · rintro rfl n; exact (protocols n).1

theorem every_week (d : Nat) (p : Person) (h : p = «rav-huna» ∨ p = «rav-hiyya-b-rav») :
    ∃ k, (d ≤ k ∧ k < d+7 ∧ marks p k) ∧ ∀ j, d ≤ j → j < d+7 → marks p j → j = k := by
  rcases h with rfl|rfl
  · simp only [(protocols _).1]
    refine ⟨d-d%7+6,⟨by omega,by omega,by omega⟩,?_⟩
    intros; omega
  · simp only [(protocols _).2]
    by_cases e : d%7 = 0
    · exact ⟨d,⟨by omega,by omega,e⟩,fun _ _ _ _ => by omega⟩
    · exact ⟨d+7-d%7,⟨by omega,by omega,by omega⟩,fun _ _ _ _ => by omega⟩

-- If departure on Friday is excluded, residue one is impossible too.
def possible (friday : Bool) (s : Nat) := 1 ≤ s ∧ s ≤ 6 ∧ (s = 1 → friday = true)
def certainWeekday (speaker : Person) (friday : Bool) (d : Nat) :=
  speaker = «rava» ∧ ∀ s, possible friday s → d%7 ≠ s

theorem departure (f : Bool) (d : Nat) :
    certainWeekday «rava» f d ↔ d%7 = 0 ∨ (d%7 = 1 ∧ f = false) := by
  simp only [certainWeekday,true_and,possible]
  constructor
  · intro h
    have t := h (d%7)
    cases f <;> simp at t ⊢ <;> omega
  · intro h s hs
    cases f <;> simp at h hs <;> omega

theorem convoy (d : Nat) :
    (certainWeekday «rava» false d ∧ ¬ certainWeekday «rava» true d) ↔ d%7 = 1 := by
  simp [departure]; omega

theorem separate_clocks (elapsed : Nat) :
    (∀ t, marks «rav-huna» t → certainWeekday «rava» true (elapsed+t)) ↔ elapsed%7 = 1 := by
  simp only [(protocols _).1,departure,Bool.true_eq_false,and_false,or_false]
  constructor
  · intro h; have := h 6 rfl; omega
  · intro _ _ _; omega

theorem cannot_identify (elapsed : Nat) :
    ¬ (∃ t, marks «rav-huna» t ∧ ∀ s, possible true s → (elapsed+t)%7 = s) := by
  rintro ⟨t,_,h⟩
  have := h 1 (by simp [possible])
  have := h 2 (by simp [possible])
  omega
end Talmud.WanderingWeek
