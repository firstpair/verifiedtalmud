import VerifiedTalmud.Catalog

namespace Talmud.EruvDefects
open Catalog

/- SOURCE: Eruvin 49a:12–16.
MODELING: Reconstruct the closing need for both of Samuel’s rulings. Exclusive use means refusal to share. Distinguish deliberate division from simple overflow. -/

def refusal (exclusiveUse : Prop) := exclusiveUse

def physical (p : Person) (divided : Prop) (overflow : Prop) := p=«shmuel-(amora)» ∧ divided ∧ ¬overflow

theorem independentObjection (exclusiveUse : Prop) (divided : Prop) (overflow : Prop) : physical «shmuel-(amora)» divided overflow ∧ ¬refusal exclusiveUse ↔ divided ∧ ¬overflow ∧ ¬exclusiveUse := by
  unfold refusal physical at *
  grind

theorem overflowLimit (exclusiveUse : Prop) (divided : Prop) (overflow : Prop) : overflow → (physical «shmuel-(amora)» divided overflow ∨ refusal exclusiveUse ↔ exclusiveUse) := by
  unfold refusal physical at *
  grind

end Talmud.EruvDefects
