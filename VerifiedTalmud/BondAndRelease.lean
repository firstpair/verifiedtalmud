import VerifiedTalmud.Catalog

namespace Talmud.BondAndRelease
open Catalog

/- SOURCE: Yevamot 51a:11–12.
MODELING: Shmuel limits his assertion to the substantial-bond account. Gamliel's treatment of the first document belongs to the other hypothesis. Consider the co-wife alone. -/

def qualification (p : Person) (bond : Prop) (released : Prop) := p=«shmuel-(amora)» ∧ (bond → ¬released)

def firstOnly (p : Person) (bond : Prop) (released : Prop) := p=«rabban-gamliel» ∧ ¬bond ∧ released

theorem jointConsistency (bond : Prop) (released : Prop) : qualification «shmuel-(amora)» bond released ∧ firstOnly «rabban-gamliel» bond released ↔ released ∧ ¬bond := by
  unfold qualification firstOnly at *
  grind

theorem restrictionIsEssential (bond : Prop) (released : Prop) : firstOnly «rabban-gamliel» bond released → ¬(¬released) ∧ qualification «shmuel-(amora)» bond released := by
  unfold qualification firstOnly at *
  grind

end Talmud.BondAndRelease
