import VerifiedTalmud.Catalog

namespace Talmud.PositiveDerivation
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:1:8.
MODELING: Abba of Carthage explains Yohanan by a prohibition derived from a positive imperative. Contrast the denial of positive violation in the final response. -/

def classify (p : Person) (derived : Prop) (positive : Prop) := p=«rebbi-abba-from-carthage» ∧ (derived → positive)

def application (positive : Prop) (breached : Prop) := positive → breached

theorem conflictCondition (derived : Prop) (positive : Prop) (breached : Prop) : classify «rebbi-abba-from-carthage» derived positive → application positive breached → ¬breached → ¬derived := by
  unfold classify application at *
  grind

theorem locateRejection (derived : Prop) (positive : Prop) (breached : Prop) : derived → ¬breached → ¬classify «rebbi-abba-from-carthage» derived positive ∨ ¬application positive breached := by
  unfold classify application at *
  grind

end Talmud.PositiveDerivation
