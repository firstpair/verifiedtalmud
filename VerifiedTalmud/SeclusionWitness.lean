import VerifiedTalmud.Catalog

namespace Talmud.SeclusionWitness
open Catalog
set_option autoImplicit false

def proof (p : Person) (d s m h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∨ s ∧ m ∧ h)

theorem reports (d s m : Prop) : (proof «rabbi-yochanan-b-napacha» d s m True ∧ ¬ proof «rabbi-yochanan-b-napacha» d s m False) ↔ s ∧ m ∧ ¬d := by
  unfold proof at *
  grind

theorem betrothal (d s h : Prop) : (proof «rabbi-yochanan-b-napacha» d s True h ∧ ¬proof «rabbi-yochanan-b-napacha» d s False h) ↔ ¬d ∧ s ∧ h := by
  unfold proof at *
  grind

end Talmud.SeclusionWitness
