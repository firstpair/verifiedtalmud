import VerifiedTalmud.Catalog

namespace Talmud.HeaveGrowth
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 9:2:3,6,8.
MODELING: One seah planted. Compare the two redemption bases at one fixed current unit price for dedicated produce. Separately model the fourth-harvest answer and the two garlic classifications. The harvest count compares only the first four harvests. No continuation beyond them is assumed. -/

def value (via who : Person) (vanishes : Prop) (stock price paid : Nat) :=
  via = «rabbi-abahu» ∧ who = «rabbi-yochanan-b-napacha» ∧
  ((vanishes ∧ paid = price) ∨ (¬ vanishes ∧ paid = stock*price))

theorem equalCost (stock price : Nat) (pos : 0 < price) :
    (∃ p, value «rabbi-abahu» «rabbi-yochanan-b-napacha» True stock price p ∧
      value «rabbi-abahu» «rabbi-yochanan-b-napacha» False stock price p) ↔ stock = 1 := by
  simp only [value, true_and,not_true_eq_false,false_and,or_false,not_false_eq_true,false_or]
  constructor
  · rintro ⟨p,eq,h⟩
    subst p
    exact Nat.eq_of_mul_eq_mul_right pos (show stock*price = 1*price by simpa using h.symm)
  · rintro rfl
    exact ⟨price,rfl,by simp⟩

def garlic (via who : Person) (grain size : Nat) :=
  via = «rabbi-abahu» ∧ who = «rabbi-yose-b-chanina» ∧ size ≤ grain

theorem larger (grain size : Nat) :
    ¬ garlic «rabbi-abahu» «rabbi-yose-b-chanina» grain size ↔ grain < size := by
  simp [garlic]

theorem differingAssessment (n price grain size : Nat) (pos : 0 < price) (more : n ≠ 1) :
    ¬ value «rabbi-abahu» «rabbi-yochanan-b-napacha»
      (garlic «rabbi-abahu» «rabbi-yose-b-chanina» grain size) n price price ↔ grain < size := by
  have ne : price ≠ n*price := by
    intro e
    exact more ((equalCost n price pos).mp ⟨price,by simp [value]; exact e⟩)
  simp [value,garlic,ne]


def restricted (via who : Person) (heave : Prop) (harvest : Nat) :=
  via = «rabbi-yaakov-b-idi» ∧ who = «rabbi-yochanan-b-napacha» ∧
    (harvest < 4 ∨ heave)

theorem fourth (i : Nat) (hi : i ≤ 4) :
    restricted «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» True i ∧
    ¬ restricted «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» False i ↔ i = 4 := by
  simp [restricted]
  omega

theorem cannotForgetKind :
    ¬ ∃ allowed : Nat → Prop, ∀ h : Prop,
      allowed 4 ↔ ¬ restricted «rabbi-yaakov-b-idi» «rabbi-yochanan-b-napacha» h 4 := by
  rintro ⟨a,t⟩
  have x := t True
  have y := t False
  simp [restricted] at x y
  exact x y

end Talmud.HeaveGrowth
