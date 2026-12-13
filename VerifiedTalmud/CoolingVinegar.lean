import VerifiedTalmud.Catalog

namespace Talmud.CoolingVinegar
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:3:1–4.
MODELING: For the vinegar and beans example, take hot and cold as the two current states. Contrast the initial temperature distinction with the subsequent objection from cooling. Do not decide that objection. -/

def initial (p : Person) (cold : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ cold

def prospective (cold cools : Prop) := cold ∨ cools

theorem contested (c k : Prop) :
    (prospective c k ∧ ¬ initial «rabbi-yochanan-b-napacha» c) ↔ ¬ c ∧ k := by
  simp [prospective,initial]
  <;> grind

theorem incompatible (cool : Nat) (before : 0 < cool) :
    ¬ ∃ verdict : Prop, ∀ t : Nat, verdict ↔ initial «rabbi-yochanan-b-napacha» (cool ≤ t) := by
  rintro ⟨v,e⟩
  have a := (e cool).mpr ⟨rfl,Nat.le_refl _⟩
  exact (Nat.not_le_of_gt before) ((e 0).mp a).2

theorem change (t u cool : Nat) :
    (¬ initial «rabbi-yochanan-b-napacha» (cool ≤ t) ∧
      initial «rabbi-yochanan-b-napacha» (cool ≤ u)) ↔ t < cool ∧ cool ≤ u := by
  simp [initial]

end Talmud.CoolingVinegar
