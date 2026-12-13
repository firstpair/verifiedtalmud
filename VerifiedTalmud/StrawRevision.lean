import VerifiedTalmud.Catalog

namespace Talmud.StrawRevision
open Catalog
set_option autoImplicit false

def scatter (p : Person) (s l b : Prop) := p=«rava» ∧ (¬s ∧ ¬l ∧ b)

theorem ordinary (s l b : Prop) (x : scatter «rava» s l b) : b ∧ ¬scatter «rava» True l b ∧ ¬scatter «rava» s True b := by
  unfold scatter at *
  grind

theorem repair (s l b : Prop) (x : ¬scatter «rava» s l b) : scatter «rava» s l True ↔ ¬s ∧ ¬l ∧ ¬b := by
  unfold scatter at *
  grind

end Talmud.StrawRevision
