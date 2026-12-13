import VerifiedTalmud.Catalog

namespace Talmud.AiringForPrestige
open Catalog

/- SOURCE: Bava Metzia 30a:2.
MODELING: Hold fixed permission for the garment alone and refusal for personal display alone. Compare alternative completions of the unresolved dual-purpose case, excluding activity with neither purpose. -/

def strict (cloth : Prop) (prestige : Prop) := cloth ∧ ¬prestige

def permissive (cloth : Prop) := cloth

theorem openQuestion (cloth : Prop) (prestige : Prop) : ¬(strict cloth prestige ↔ permissive cloth) ↔ cloth ∧ prestige := by
  unfold strict permissive at *
  grind

theorem commonDenial (cloth : Prop) (prestige : Prop) : cloth ∨ prestige → (¬strict cloth prestige ∧ ¬permissive cloth ↔ prestige ∧ ¬cloth) := by
  unfold strict permissive at *
  grind

end Talmud.AiringForPrestige
