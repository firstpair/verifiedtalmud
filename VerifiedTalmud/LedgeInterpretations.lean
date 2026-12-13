import VerifiedTalmud.Catalog

namespace Talmud.LedgeInterpretations
open Catalog

/- SOURCE: Zevachim 65a:16–18.
MODELING: Compare the cited vertical band no more than one cubit below the ledge, counting zero as the ledge level. In Abaye and Rava's explanation availability of the ledge for the arrangement permits the extension, while Rabbi Nehemiah's restrictive view excludes the extension. Model validity on this dimension alone. -/

def firstView (unit : Nat) (drop : Nat) (ledgeAvailable : Prop) := drop=0 ∨ (ledgeAvailable ∧ drop≤unit)

def restricted (p : Person) (drop : Nat) := p=«rabbi-nehemiyah» ∧ drop=0

theorem disputedBand (unit : Nat) (drop : Nat) (ledgeAvailable : Prop) : firstView unit drop ledgeAvailable ∧ ¬restricted «rabbi-nehemiyah» drop ↔ ledgeAvailable ∧ 0<drop ∧ drop≤unit := by
  unfold firstView restricted at *
  grind

theorem upperBoundary (unit : Nat) : 0<unit → firstView unit unit True ∧ ¬restricted «rabbi-nehemiyah» unit ∧ firstView unit 0 True ∧ restricted «rabbi-nehemiyah» 0 := by
  unfold firstView restricted at *
  grind

end Talmud.LedgeInterpretations
