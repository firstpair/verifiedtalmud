import VerifiedTalmud.Catalog

namespace Talmud.SpiceRisk
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:7:1–2.
MODELING: Compare the appeal to the preference for Simeon over Meir with the passage’s final identification of the anonymous prohibition. Model the priority of that identification here only. Small portions are a reported practice, without assigning them an independent ruling. -/

def selected (anonymous pairwise : Prop) (p : Person) :=
  (anonymous ∧ p=«rabbi-meir») ∨
  (¬anonymous ∧ pairwise ∧ p=«shimon-bar-yochai»)

theorem unique (a b : Prop) (p q : Person)
    (x : selected a b p) (y : selected a b q) : p=q := by
  unfold selected at *
  grind

theorem coverage (a b : Prop) : (∃ p, selected a b p) ↔ a ∨ b := by
  constructor
  · rintro ⟨p,h⟩
    unfold selected at h
    grind
  · intro h
    by_cases e : a
    · exact ⟨«rabbi-meir»,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨«shimon-bar-yochai»,by unfold selected; grind⟩

theorem reversal (a b : Prop) :
    (selected False b «shimon-bar-yochai» ∧ selected a b «rabbi-meir») ↔ a ∧ b := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold selected
  grind

end Talmud.SpiceRisk
