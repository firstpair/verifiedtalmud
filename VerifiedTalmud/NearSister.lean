import VerifiedTalmud.Catalog

namespace Talmud.NearSister
open Catalog

/- SOURCE: Yevamot 60b:1.
MODELING: Compare Shimon’s ordinary fitness criterion with the special inclusion by kinship. Close denotes satisfaction of that special reading only. -/

def usual (p : Person) (fit : Prop) := p=«shimon-bar-yochai» ∧ fit

def expanded (fit : Prop) (close : Prop) := fit ∨ close

theorem exceptionalCases (fit : Prop) (close : Prop) : expanded fit close ∧ ¬usual «shimon-bar-yochai» fit ↔ close ∧ ¬fit := by
  unfold usual expanded at *
  grind

theorem noDisplacement (fit : Prop) (close : Prop) : (usual «shimon-bar-yochai» fit ↔ expanded fit close) ↔ (close → fit) := by
  unfold usual expanded at *
  grind

end Talmud.NearSister
