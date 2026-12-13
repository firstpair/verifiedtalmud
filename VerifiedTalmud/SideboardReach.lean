import VerifiedTalmud.Catalog

namespace Talmud.SideboardReach
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:7:1–2.
MODELING: Use the reach test reported from Sheshet and the additional permission to pour. Compare distances to the side table in equal units. -/

def concern (p : Person) (distance reach : Nat) (pour : Prop) := p=«rav-sheshet» ∧ (distance≤reach ∨ pour)

theorem gap (d r : Nat) : concern «rav-sheshet» d r True ∧ ¬concern «rav-sheshet» d r False ↔ r<d := by
  unfold concern at *
  grind

theorem edge (d r : Nat) (a : Prop) : concern «rav-sheshet» d r a ∧ ¬concern «rav-sheshet» (d+1) r a ↔ d=r ∧ ¬a := by
  unfold concern at *
  grind

end Talmud.SideboardReach
