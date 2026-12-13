import VerifiedTalmud.Catalog

namespace Talmud.ProminenceInference
open Catalog
set_option autoImplicit false

def publicity (p : Person) (g r e : Prop) := p=«rav-nachman-b-yaakov» ∧ ((g ∧ e → r))

theorem infer (g r e : Prop) (x : publicity «rav-nachman-b-yaakov» g r e) (y : g) (z : ¬r) : ¬e := by
  unfold publicity at *
  grind

theorem limit (g r : Prop) : (publicity «rav-nachman-b-yaakov» g r True ∧ publicity «rav-nachman-b-yaakov» g r False) ↔ ¬g ∨ r := by
  unfold publicity at *
  grind

end Talmud.ProminenceInference
