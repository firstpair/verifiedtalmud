import VerifiedTalmud.Catalog

namespace Talmud.ChamberEvidence
open Catalog
set_option autoImplicit false

def chambers (p : Person) (r m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (r ∧ ¬m)

theorem necessary (r m : Prop) (x : chambers «rabbi-yehudah-b-ilai» r m) : (m → r) ∧ ¬(r → m) ∧ ¬(m ↔ r) := by
  unfold chambers at *
  grind

theorem distinguish (r m : Prop) (k : Prop) (x : chambers «rabbi-yehudah-b-ilai» r m) (h : m ↔ r ∧ k) : ¬k ∧ ¬ chambers «rabbi-yehudah-b-ilai» r True ∧ ¬(r ↔ k) := by
  unfold chambers at *
  grind

end Talmud.ChamberEvidence
