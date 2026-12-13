import VerifiedTalmud.Catalog

namespace Talmud.ReportWitnesses
open Catalog
set_option autoImplicit false

def evidence (w d c r : Prop) := ((c → w ∧ d) ∧ (r → ¬d))

theorem failure (w d c r : Prop) (x : evidence w d c r) (q : r) : ¬c ∧ ¬d := by
  unfold evidence at *
  grind

theorem both (w c r : Prop) : (evidence w True c r ∨ evidence w False c r) ↔ (c → w ∧ ¬r) := by
  unfold evidence at *
  grind

end Talmud.ReportWitnesses
