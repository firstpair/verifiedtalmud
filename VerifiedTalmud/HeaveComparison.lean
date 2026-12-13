import VerifiedTalmud.Catalog

namespace Talmud.HeaveComparison
open Catalog
set_option autoImplicit false

def diet (p : Person) (t b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (t ∧ ¬b)

theorem challenge (t b : Prop) (h : diet «rabbi-yochanan-b-napacha» t b) : ¬(t → b) ∧ (b → t) := by
  unfold diet at *
  grind

theorem qualification (t b g : Prop) (x : diet «rabbi-yochanan-b-napacha» t b) : ((t ∧ ¬g) → b) ↔ g := by
  unfold diet at *
  grind

end Talmud.HeaveComparison
