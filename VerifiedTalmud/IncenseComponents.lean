import VerifiedTalmud.Catalog

namespace Talmud.IncenseComponents
open Catalog
set_option autoImplicit false

def loaves (p : Person) (b i : Prop) := p=«rava» ∧ (¬b ∧ i)

theorem defect (i : Prop) : (loaves «rava» False i ∧ ¬ loaves «rava» True i) ↔ i := by
  unfold loaves at *
  grind

theorem inference (b i : Prop) (x : ¬ loaves «rava» b i) (h : i) : b ∧ loaves «rava» (¬b) i := by
  unfold loaves at *
  grind

end Talmud.IncenseComponents
