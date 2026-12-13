import VerifiedTalmud.Catalog

namespace Talmud.SeparateDedications
open Catalog

/- SOURCE: Temurah 10b:1–5.
MODELING: In Yohanan’s two teachings model possible effects of expressly dedicating the unborn offspring and of including it with its mother as independent propositions. Exclusion is a separate operation. -/

def separateDedications (p : Person) (direct : Prop) (included : Prop) (excluded : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (direct ∨ (included ∧ ¬excluded))

theorem criterion (direct : Prop) (included : Prop) : separateDedications «rabbi-yochanan-b-napacha» direct included False ∧ ¬separateDedications «rabbi-yochanan-b-napacha» direct included True ↔ included ∧ ¬direct := by
  unfold separateDedications at *
  grind

theorem consequence (direct : Prop) (included : Prop) : separateDedications «rabbi-yochanan-b-napacha» direct included True ↔ direct := by
  unfold separateDedications at *
  grind

end Talmud.SeparateDedications
