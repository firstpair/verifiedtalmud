import VerifiedTalmud.Catalog

namespace Talmud.DescendingCases
open Catalog
set_option autoImplicit false

def excluded (p : Person) (a h n : Prop) := p=«rabbi-chanina-b-chama» ∧ (a ∨ h ∨ n)

theorem distinct (a h n : Prop) : (excluded «rabbi-chanina-b-chama» a h n ∧ ¬excluded «rabbi-chanina-b-chama» a h False) ↔ n ∧ ¬a ∧ ¬h := by
  unfold excluded at *
  grind

theorem narrow (a h n : Prop) (u : ¬h) (v : ¬n) (w : excluded «rabbi-chanina-b-chama» a h n) : a ∧ ¬excluded «rabbi-chanina-b-chama» False h n := by
  unfold excluded at *
  grind

end Talmud.DescendingCases
