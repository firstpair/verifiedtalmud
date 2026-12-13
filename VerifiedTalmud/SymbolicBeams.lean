import VerifiedTalmud.Catalog

namespace Talmud.SymbolicBeams
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 4:2:6.
MODELING: The roof-edge rejection and Jeremiah’s permission for the four-pillar frame are conditional precedents. Test the proposed identification of their objects. -/

def edgeCase (edge : Prop) (allowed : Prop) := edge → ¬allowed

def frameCase (p : Person) (frame : Prop) (allowed : Prop) := p=«rabbi-yirmeyah» ∧ (frame → allowed)

theorem nonidentification (edge : Prop) (frame : Prop) (allowed : Prop) : edgeCase edge allowed → frameCase «rabbi-yirmeyah» frame allowed → frame → ¬edge := by
  unfold edgeCase frameCase at *
  grind

theorem verdictRecovery (edge : Prop) (frame : Prop) (allowed : Prop) : edge ∨ frame → edgeCase edge allowed → frameCase «rabbi-yirmeyah» frame allowed → (allowed ↔ frame) := by
  unfold edgeCase frameCase at *
  grind

end Talmud.SymbolicBeams
