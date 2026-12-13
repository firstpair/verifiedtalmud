import VerifiedTalmud.Catalog

namespace Talmud.OrlahDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 3:1:5.
MODELING: Yohanan’s explanation turns on clarity of a relevant negative command. Test an eating prohibition as a proposed substitute, preserving the unresolved orlah question. -/

def standard (p : Person) (explicitBenefit : Prop) (liability : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (liability → explicitBenefit)

def substitute (explicitEating : Prop) (liability : Prop) := explicitEating → liability

theorem substitutionCost (explicitEating : Prop) (explicitBenefit : Prop) (liability : Prop) : standard «rabbi-yochanan-b-napacha» explicitBenefit liability → substitute explicitEating liability → explicitEating → explicitBenefit := by
  unfold standard substitute at *
  grind

theorem missingCommand (explicitEating : Prop) (explicitBenefit : Prop) (liability : Prop) : explicitEating → ¬explicitBenefit → (standard «rabbi-yochanan-b-napacha» explicitBenefit liability ↔ ¬liability) := by
  unfold standard at *
  grind

end Talmud.OrlahDistinction
