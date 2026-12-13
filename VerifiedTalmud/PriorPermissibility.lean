import VerifiedTalmud.Catalog

namespace Talmud.PriorPermissibility
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:2:3.
MODELING: Compare unrestricted reliance on earlier permissibility to the restriction in the replies to Johanan and Lakish concerning Simeon’s view. -/

def wide (permitted : Prop) (admit : Prop) := permitted → admit

def limited (p : Person) (permitted : Prop) (paternal : Prop) (admit : Prop) := p=«shimon-bar-yochai» ∧ (permitted ∧ paternal → admit)

theorem counterexampleClass (permitted : Prop) (paternal : Prop) (admit : Prop) : limited «shimon-bar-yochai» permitted paternal admit ∧ ¬wide permitted admit ↔ permitted ∧ ¬paternal ∧ ¬admit := by
  unfold wide limited at *
  grind

theorem withinFamily (permitted : Prop) (paternal : Prop) (admit : Prop) : paternal → (wide permitted admit ↔ limited «shimon-bar-yochai» permitted paternal admit) := by
  unfold wide limited at *
  grind

end Talmud.PriorPermissibility
