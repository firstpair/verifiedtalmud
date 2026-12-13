import VerifiedTalmud.Catalog

namespace Talmud.PoleQualification
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:3:5.
MODELING: Mana qualifies the objection based on Samuel’s four-handbreadth stem. Test only the availability of this objection, independently of height measured in cubits. -/

def objection (p : Person) (width : Nat) (tableTop : Prop) := p=«shmuel-(amora)» ∧ width=4 ∧ tableTop

def caseRule (height : Nat) (fixed : Prop) := fixed ∧ height=100

theorem heightInsufficient (height : Nat) (width : Nat) (fixed : Prop) (tableTop : Prop) : caseRule height fixed → ¬tableTop → ¬objection «shmuel-(amora)» width tableTop := by
  unfold objection caseRule at *
  grind

theorem relevantDifference (width : Nat) : objection «shmuel-(amora)» width True ∧ ¬objection «shmuel-(amora)» width False ↔ width=4 := by
  unfold objection at *
  grind

end Talmud.PoleQualification
