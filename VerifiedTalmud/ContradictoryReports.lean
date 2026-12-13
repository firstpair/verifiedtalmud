import VerifiedTalmud.Catalog

namespace Talmud.ContradictoryReports
open Catalog
set_option autoImplicit false

def liability (p : Person) (d n r : Prop) := p=«rav-yosef-b-chiyya» ∧ ((d ↔ n) ∧ (n ↔ r))

theorem chain (d n r : Prop) (x : liability «rav-yosef-b-chiyya» d n r) : (d ↔ r) ∧ (¬d ↔ ¬r) := by
  unfold liability at *
  grind

theorem difference (d n r e f u : Prop) (x : liability «rav-yosef-b-chiyya» d n r) (y : liability «rav-yosef-b-chiyya» e f u) (a : ¬(r ↔ u)) : ¬(d ↔ e) ∧ ¬(n ↔ f) := by
  unfold liability at *
  grind

end Talmud.ContradictoryReports
