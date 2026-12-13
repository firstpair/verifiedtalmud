import VerifiedTalmud.Catalog

namespace Talmud.DocumentFreedom
open Catalog
set_option autoImplicit false

def evidence (p : Person) (w d g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((w ∧ d → g) ∧ (w ∧ g → d))

theorem document (w d g : Prop) (x : evidence «rabbi-yochanan-b-napacha» w d g) (a : w) : (¬g ↔ ¬d) ∧ ¬evidence «rabbi-yochanan-b-napacha» w (¬d) g := by
  unfold evidence at *
  by_cases d <;> grind

theorem prospective (d : Prop) : evidence «rabbi-yochanan-b-napacha» False d True ∧ evidence «rabbi-yochanan-b-napacha» False d False ∧ ¬(evidence «rabbi-yochanan-b-napacha» True d True ∧ evidence «rabbi-yochanan-b-napacha» True d False) := by
  unfold evidence at *
  grind

end Talmud.DocumentFreedom
