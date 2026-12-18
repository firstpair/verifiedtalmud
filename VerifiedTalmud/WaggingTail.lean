import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaggingTail
open Catalog
set_option autoImplicit false

def analogy (p q : Person) (t d n h : Prop) := ((p=«rabbi-oshaya» ∧ q=«yehuda-nesia-tail-discussion») ∨ (p=«yehuda-nesia-tail-discussion» ∧ q=«rabbi-oshaya»)) ∧ ((t ↔ d ∧ n) ∧ (h ↔ d ∧ False))

theorem distinction (t d n h : Prop) (x : analogy «rabbi-oshaya» «yehuda-nesia-tail-discussion» t d n h) : (¬(t ↔ h) ↔ d ∧ n) := by
  unfold analogy at *
  grind

theorem counterexample (t d n h : Prop) (x : analogy «yehuda-nesia-tail-discussion» «rabbi-oshaya» t d n h) (q : d) : ¬((d → t) ∧ (d → h)) ∧ (¬t → ¬n) := by
  unfold analogy at *
  grind

end Talmud.WaggingTail
