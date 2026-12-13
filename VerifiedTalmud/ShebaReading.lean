import VerifiedTalmud.Catalog

namespace Talmud.ShebaReading
open Catalog
set_option autoImplicit false

def referent (p : Person) (k w : Prop) := p=«rabbi-yonatan» ∧ (k ∧ ¬w)

theorem exclusive (v : Prop) : ¬referent «rabbi-yonatan» v v := by
  unfold referent at *
  grind

theorem scope (k w : Prop) (x : referent «rabbi-yonatan» k w) (h : Prop) : (k ∧ h → w) ↔ ¬h := by
  unfold referent at *
  grind

end Talmud.ShebaReading
