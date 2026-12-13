import VerifiedTalmud.Catalog

namespace Talmud.VowerMeans
open Catalog
set_option autoImplicit false

def offer (p : Person) (v s : Prop) := p=«rabbi-yitzhak» ∧ (v ∧ s)

theorem valuation (v s : Prop) : (v ∧ ¬offer «rabbi-yitzhak» v s) ↔ v ∧ ¬s := by
  unfold offer at *
  grind

theorem sponsor (v s : Prop) (x : s) : (offer «rabbi-yitzhak» v s ↔ v) ∧ ¬offer «rabbi-yitzhak» False s := by
  unfold offer at *
  grind

end Talmud.VowerMeans
