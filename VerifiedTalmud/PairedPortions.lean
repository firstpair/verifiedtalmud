import VerifiedTalmud.Catalog

namespace Talmud.PairedPortions
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:4:9.
MODELING: Use only the two specific misunderstandings about a single separation. Require at least one portion. -/

def risk (burn : Prop) (give : Prop) := (burn ∧ ¬give) ∨ (give ∧ ¬burn)

theorem uniqueSolution (burn : Prop) (give : Prop) : burn ∨ give → (¬risk burn give ↔ burn ∧ give) := by
  unfold risk at *
  grind

theorem removingEither (burn : Prop) (give : Prop) : burn ∨ give → ¬risk burn give → risk False give ∧ risk burn False := by
  unfold risk at *
  grind

end Talmud.PairedPortions
