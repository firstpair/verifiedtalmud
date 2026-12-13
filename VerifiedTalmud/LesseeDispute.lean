import VerifiedTalmud.Catalog

namespace Talmud.LesseeDispute
open Catalog
set_option autoImplicit false

def account (p : Person) (g f j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((f ↔ g) ∧ ¬j)

theorem correspondence (g f r : Prop) (a : account «rabbi-yochanan-b-napacha» g f False) (b : account «rabbi-yochanan-b-napacha» g r False) : (f ↔ r) ∧ (¬f → ¬g) := by
  unfold account at *
  grind

theorem contrast (f r : Prop) : (account «rabbi-yochanan-b-napacha» True f False ∧ account «rabbi-yochanan-b-napacha» False r False) ↔ f ∧ ¬r := by
  unfold account at *
  grind

end Talmud.LesseeDispute
