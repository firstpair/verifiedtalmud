import VerifiedTalmud.Catalog

namespace Talmud.DedicationOutsideTemple
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 8:4:1.
MODELING: For first fruits outside the Temple period distinguish a duty to bring from the effect of voluntary declaration. Compare Shimon's rejection of sanctity in this case with the first view. -/

def first (temple : Prop) (declared : Prop) (applies : Prop) (holy : Prop) := ¬temple ∧ ¬applies ∧ (declared → holy)

def second (p : Person) (temple : Prop) (declared : Prop) (applies : Prop) (holy : Prop) := p=«shimon-bar-yochai» ∧ ¬temple ∧ ¬applies ∧ (declared → ¬holy)

theorem commonGroundInsufficient (temple : Prop) (declared : Prop) (applies : Prop) (holy : Prop) : first temple declared applies holy → second «shimon-bar-yochai» temple declared applies holy → ¬declared := by
  unfold first second at *
  grind

theorem conflationDiscriminates (temple : Prop) (declared : Prop) (applies : Prop) (holy : Prop) : declared → (first temple declared applies holy → ¬(holy → applies)) ∧ (second «shimon-bar-yochai» temple declared applies holy → (holy → applies)) := by
  unfold first second at *
  grind

end Talmud.DedicationOutsideTemple
