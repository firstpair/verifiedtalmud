import VerifiedTalmud.Catalog

namespace Talmud.PlankTests
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:7:1–2.
MODELING: Compare the initial descriptions of the dispute as isolated tests. Four means the stated four-handbreadth case. The later ladder and beam arguments challenge treating the tests as exclusive. No final legal resolution is inferred. -/

def highlights (p : Person) (four polished : Prop) :=
  (p = rav ∧ four) ∨ (p = «rabbi-yochanan-b-napacha» ∧ polished)

theorem sameScope (f p : Prop) :
    (highlights rav f p ↔ highlights «rabbi-yochanan-b-napacha» f p) ↔
    (f ↔ p) := by
  have h : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [highlights,h,Ne.symm h]

theorem independent :
    highlights rav True False ∧ ¬highlights «rabbi-yochanan-b-napacha» True False ∧
    highlights «rabbi-yochanan-b-napacha» False True ∧ ¬highlights rav False True := by
  have h : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [highlights,h,Ne.symm h]

theorem jointCoverage (f p : Prop) :
    (highlights rav f p ∨ highlights «rabbi-yochanan-b-napacha» f p) ↔
    (∀ admits : Prop, (f → admits) → (p → admits) → admits) := by
  have h : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  simp only [highlights,h,Ne.symm h]
  constructor
  · grind
  · intro k
    have := k (f ∨ p) Or.inl Or.inr
    grind

end Talmud.PlankTests
