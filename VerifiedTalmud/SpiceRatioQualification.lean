import VerifiedTalmud.Catalog

namespace Talmud.SpiceRatioQualification
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:4.
MODELING: Take the Caesarean qualification of the exception reported from Rabbi Yehoshua ben Levi as one part spice to three wine. Compare this with one part in three total. No practical safety claim. -/

def ratio (p : Person) (spice : Nat) (wine : Nat) (total : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 0<spice ∧ wine=3*spice ∧ total=spice+wine

theorem quarterTotal (spice : Nat) (wine : Nat) (total : Nat) : ratio «rabbi-yehoshua-b-levi» spice wine total → total=4*spice ∧ total≠3*spice := by
  unfold ratio at *
  grind

theorem recoveringWine (spice : Nat) (wine : Nat) (total : Nat) : ratio «rabbi-yehoshua-b-levi» spice wine total → 2*(wine-spice)=total := by
  unfold ratio at *
  grind

end Talmud.SpiceRatioQualification
