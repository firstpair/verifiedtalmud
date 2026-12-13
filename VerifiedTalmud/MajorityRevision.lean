import VerifiedTalmud.Catalog

namespace Talmud.MajorityRevision
open Catalog

/- SOURCE: Kiddushin 57b:2.
MODELING: Read the revised statement in the name of Shimon ben Yohai as excluding a strict forbidden majority in a finite comparison class. The example contributes at least one exception. -/

def revised (p : Person) (forbidden : Nat) (total : Nat) := p=«shimon-bar-yochai» ∧ 2*forbidden≤total

def exception (p : Person) (forbidden : Nat) := p=«rabbi-yirmeyah» ∧ forbidden>0

theorem minimumComparisonClass (forbidden : Nat) (total : Nat) : revised «shimon-bar-yochai» forbidden total → exception «rabbi-yirmeyah» forbidden → 2≤total ∧ forbidden<total := by
  unfold revised exception at *
  grind

theorem lossOfRoom (forbidden : Nat) (total : Nat) : revised «shimon-bar-yochai» forbidden total → exception «rabbi-yirmeyah» forbidden → (¬revised «shimon-bar-yochai» forbidden (total-1) ↔ total=2*forbidden) := by
  unfold revised exception at *
  grind

end Talmud.MajorityRevision
