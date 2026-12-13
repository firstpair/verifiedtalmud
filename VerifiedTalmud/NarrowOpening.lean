import VerifiedTalmud.Catalog

namespace Talmud.NarrowOpening
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:27.
MODELING: Treat Joshua ben Levi's fingertip criterion as a width test with equality admitting entry. The basket example motivates a separate exclusion for another exit. -/

def size (p : Person) (width : Nat) (tip : Nat) := p=«rabbi-yehoshua-b-levi» ∧ width<tip

def joint (width : Nat) (tip : Nat) (alternativeExit : Prop) := width<tip ∧ ¬alternativeExit

theorem basketDistinction (width : Nat) (tip : Nat) (alternativeExit : Prop) : size «rabbi-yehoshua-b-levi» width tip ∧ ¬joint width tip alternativeExit ↔ width<tip ∧ alternativeExit := by
  unfold size joint at *
  grind

theorem widthBoundary (width : Nat) (tip : Nat) (alternativeExit : Prop) : ¬alternativeExit → (joint width tip alternativeExit ∧ ¬size «rabbi-yehoshua-b-levi» (width+1) tip ↔ width+1=tip) := by
  unfold size joint at *
  grind

end Talmud.NarrowOpening
