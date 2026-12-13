import VerifiedTalmud.Catalog

namespace Talmud.TwoSuccessors
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:8:5.
MODELING: Study the special branch where both successors predecease the first beneficiary. Use strict inequalities, not a ruling for simultaneous deaths. Keep acquisition separate from power to give. -/

def vest (p : Person) (first second third : Nat) :=
  p = rabi ∧ second < first ∧ third < first
def restricted (p : Person) (terminal ordinary : Prop) :=
  (p = «rabbi-yannai» ∧ ¬ terminal) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬ terminal ∧ ¬ ordinary)

theorem lastDeath (a b c : Nat) :
    vest rabi a b c ↔ max b c < a := by
  simp [vest]
  <;> omega

theorem distinctPowers (a b c : Nat) (h : vest rabi a b c) :
    ∃ t o, vest rabi a b c ∧ restricted «rabbi-yochanan-b-napacha» t o ∧ ¬ t ∧ ¬ o := by
  exact ⟨False,False,h,Or.inr ⟨rfl,id,id⟩,id,id⟩

theorem additional (t o : Prop) :
    (restricted «rabbi-yannai» t o ∧ ¬ restricted «rabbi-yochanan-b-napacha» t o) ↔
    ¬ t ∧ o := by
  have ne : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [restricted,ne,Ne.symm ne]
  <;> grind

end Talmud.TwoSuccessors
