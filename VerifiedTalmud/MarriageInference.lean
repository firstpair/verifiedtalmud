import VerifiedTalmud.Catalog

namespace Talmud.MarriageInference
open Catalog

/- SOURCE: Yevamot 61b:15–17.
MODELING: Apply each school’s minimum separately to the final reconciliation with Shmuel. Assume otherwise eligible marriage. No school identified with its founder. -/

def shammaiCase (p : Person) (sons : Nat) (wife : Prop) (fertile : Prop) := p=«shmuel-(amora)» ∧ wife ∧ (fertile ∨ 2≤sons)

def hillelCase (p : Person) (sons : Nat) (daughters : Nat) (wife : Prop) (fertile : Prop) := p=«shmuel-(amora)» ∧ wife ∧ (fertile ∨ 1≤sons ∧ 1≤daughters)

theorem sonsAlone (sons : Nat) (daughters : Nat) (wife : Prop) (fertile : Prop) : shammaiCase «shmuel-(amora)» sons wife fertile ∧ ¬hillelCase «shmuel-(amora)» sons daughters wife fertile ↔ wife ∧ ¬fertile ∧ 2≤sons ∧ daughters=0 := by
  unfold shammaiCase hillelCase at *
  grind

theorem mixedChildren (sons : Nat) (daughters : Nat) (wife : Prop) (fertile : Prop) : hillelCase «shmuel-(amora)» sons daughters wife fertile ∧ ¬shammaiCase «shmuel-(amora)» sons wife fertile ↔ wife ∧ ¬fertile ∧ sons=1 ∧ 0<daughters := by
  unfold shammaiCase hillelCase at *
  grind

end Talmud.MarriageInference
