import VerifiedTalmud.Catalog

namespace Talmud.AbroadCertainty
open Catalog
set_option autoImplicit false

def orla (p : Person) (l c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∨ c)

theorem difference (c : Prop) : (orla «rabbi-yochanan-b-napacha» True c ∧ ¬orla «rabbi-yochanan-b-napacha» False c) ↔ ¬c := by
  unfold orla at *
  grind

theorem evidence (l : Prop) : (orla «rabbi-yochanan-b-napacha» l True ∧ ¬orla «rabbi-yochanan-b-napacha» l False) ↔ ¬l := by
  unfold orla at *
  grind

end Talmud.AbroadCertainty
