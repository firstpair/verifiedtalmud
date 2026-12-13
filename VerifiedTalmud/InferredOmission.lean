import VerifiedTalmud.Catalog

namespace Talmud.InferredOmission
open Catalog
set_option autoImplicit false

def omission (p : Person) (i s r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i ∧ ¬s → ¬r))

theorem exception (i s r : Prop) (h : omission «rabbi-yochanan-b-napacha» i s r) (x : i ∧ r) : s ∧ ¬(i → ¬r) := by
  unfold omission at *
  grind

theorem inference (i s r : Prop) (h : omission «rabbi-yochanan-b-napacha» i s r) (x : i) (y : ¬s) : ¬r ∧ ¬(¬r → ¬i) := by
  unfold omission at *
  grind

end Talmud.InferredOmission
