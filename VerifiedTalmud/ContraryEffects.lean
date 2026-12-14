import VerifiedTalmud.Catalog

namespace Talmud.ContraryEffects
open Catalog

/- SOURCE: Pesachim 42b:2.
MODELING: Treat the maxim and exceptions as an internal logical classification, not medical advice. Assume each effect has only two possible values. -/

def rule (special : Prop) (one : Prop) (other : Prop) := (special → one ∧ other) ∧ (¬special → (one ↔ ¬other))

theorem equalEffects (special : Prop) (one : Prop) (other : Prop) : rule special one other → ((one ↔ other) ↔ special) := by
  unfold rule at *
  grind

theorem impossiblePair (special : Prop) (one : Prop) (other : Prop) : rule special one other → one ∨ other := by
  unfold rule at *
  grind

end Talmud.ContraryEffects
