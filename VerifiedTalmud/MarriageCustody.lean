import VerifiedTalmud.Catalog

namespace Talmud.MarriageCustody
open Catalog
set_option autoImplicit false

def qualification (p : Person) (k r c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → (c ↔ k)) ∧ (¬r → c))

theorem split (k : Prop) : (qualification «rabbi-yochanan-b-napacha» k False True ∧ ¬qualification «rabbi-yochanan-b-napacha» k True True) ↔ ¬k := by
  unfold qualification at *
  grind

theorem diagnose (k r c : Prop) (h : qualification «rabbi-yochanan-b-napacha» k r c) : (¬c ↔ r ∧ ¬k) ∧ (k → c) := by
  unfold qualification at *
  grind

end Talmud.MarriageCustody
