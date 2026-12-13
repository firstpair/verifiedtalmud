import VerifiedTalmud.FastDuties
/-! Taanit 14a:14–14b:6. MODEL: an authorization to continue is
tested only against the stated ceiling and an answer. Treat Rabbi
Ami's objection as a general burden limit and compare the rain-only
report. No identification between the Nasi who decreed fasts and
Rabbi who states a rationale. -/
namespace Talmud.FastCeiling
open Catalog

def ceiling (p : Person) (rain : Prop) (n : Nat) :=
  ((p = «rabbi-ammi» ∨ p = «rabi») ∧ n ≤ 13) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ (rain → n ≤ 13))
def allowed (p : Person) (rain : Prop) (answer : Option Nat) (n : Nat) :=
  1 ≤ n ∧ (∀ t, answer = some t → n ≤ t) ∧ ceiling p rain n

theorem joined (p : Person) (h : p = «rabbi-ammi» ∨ p = «rabi») (r : Prop)
    (a : Option Nat) (n : Nat) :
    allowed p r a n ↔ FastDuties.active n ∧ ∀ t, a = some t → n ≤ t := by
  have ne : p ≠ «rabbi-yochanan-b-napacha» := by rcases h with rfl|rfl <;> decide
  simp [allowed,ceiling,h,ne,FastDuties.active,and_assoc,and_comm]

theorem rainfall (p : Person) (h : p = «rabbi-ammi» ∨ p = «rabi» ∨ p = «rabbi-yochanan-b-napacha»)
    (n : Nat) :
    allowed p True none n ↔ FastDuties.active n := by
  rcases h with rfl|rfl|rfl <;> simp [allowed,ceiling,FastDuties.active]

theorem dispute (r : Prop) (a : Option Nat) (n : Nat) :
    (allowed «rabbi-yochanan-b-napacha» r a n ∧ ¬ allowed «rabbi-ammi» r a n) ↔
    ¬ r ∧ 13 < n ∧ ∀ t, a = some t → n ≤ t := by
  simp [allowed,ceiling,show «rabbi-ammi» ≠ «rabbi-yochanan-b-napacha» by decide,
    show «rabbi-yochanan-b-napacha» ≠ «rabbi-ammi» by decide,
    show «rabbi-yochanan-b-napacha» ≠ «rabi» by decide]
  grind

theorem earliest (r : Prop) (a : Option Nat) :
    (∃ n, allowed «rabbi-yochanan-b-napacha» r a n ∧ ¬ allowed «rabbi-ammi» r a n) ↔
    (allowed «rabbi-yochanan-b-napacha» r a 14 ∧ ¬ allowed «rabbi-ammi» r a 14) := by
  simp only [dispute]
  constructor
  · rintro ⟨n,h,e,f⟩
    refine ⟨h,by decide,fun t ht => ?_⟩
    have := f t ht; omega
  · exact fun h => ⟨14,h⟩

theorem limited (t n : Nat) :
    (allowed «rabbi-yochanan-b-napacha» False (some t) n ∧ ¬ allowed «rabbi-ammi» False (some t) n) ↔
    14 ≤ n ∧ n ≤ t := by rw [dispute]; simp; omega

theorem no_fixed_bound (bound : Nat) :
    ∃ n, bound < n ∧ allowed «rabbi-yochanan-b-napacha» False none n ∧
      ¬ allowed «rabbi-ammi» False none n := by
  refine ⟨bound+14,by omega,?_⟩
  rw [dispute]; simp

-- In the Nineveh question the choice of blessing and the local need
-- are separate. Do not infer a location's weather from the speakers.
inductive Place where | years | hearsPrayer
open Place
def answer (p : Person) (b : Place) :=
  ((p = «rabi» ∨ p = «rav-sheshet») ∧ b = hearsPrayer) ∨
  (p = «rav-nachman-b-yaakov» ∧ b = years)

theorem concurs (p : Person) :
    (∃ b, answer «rabi» b ∧ answer p b) ↔ p = «rabi» ∨ p = «rav-sheshet» := by
  simp [answer,show «rabi» ≠ «rav-nachman-b-yaakov» by decide]

theorem unique_dissent (p : Person) :
    ((∃ b, answer p b) ∧ ¬ ∃ b, answer «rav-sheshet» b ∧ answer p b) ↔
    p = «rav-nachman-b-yaakov» := by
  have ne : «rav-sheshet» ≠ «rav-nachman-b-yaakov» := by decide
  have nr : «rabi» ≠ «rav-nachman-b-yaakov» := by decide
  simp [answer,ne]
  grind
end Talmud.FastCeiling
