import VerifiedTalmud.Catalog

namespace Talmud.ChamberAndSeparation
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:1:16.
MODELING: Distinguish the lodging requirement associated with Rabbi Yohanan from the separate concern of Ben Beteira. Test adequacy of the two rationales within the stated period. -/

def lodging (p : Person) (chamber : Prop) (complies : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (complies → chamber)

def separation (abstains : Prop) (complies : Prop) := complies → abstains

theorem jointConstraint (chamber : Prop) (abstains : Prop) (complies : Prop) : complies → (lodging «rabbi-yochanan-b-napacha» chamber complies ∧ separation abstains complies ↔ chamber ∧ abstains) := by
  unfold lodging separation at *
  grind

theorem independentGrounds  : lodging «rabbi-yochanan-b-napacha» True True ∧ ¬separation False True ∧ separation True True ∧ ¬lodging «rabbi-yochanan-b-napacha» False True := by
  unfold lodging separation at *
  grind

end Talmud.ChamberAndSeparation
