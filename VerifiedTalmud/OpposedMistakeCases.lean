import VerifiedTalmud.Catalog

namespace Talmud.OpposedMistakeCases
open Catalog

/- SOURCE: Pesachim 72a:12–15.
MODELING: In the two calendrical cases track only the liability judgments reported in Rabbi Meir's account. Pending denotes an outstanding Sabbath duty in the first case. Test the objection's comparison only under that common background. -/

def report (p : Person) (firstLiable : Prop) (secondLiable : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ firstLiable ∧ ¬secondLiable

def comparison (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) := pending → (firstLiable → secondLiable)

theorem limitOfComparison (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) : report «rabbi-yehoshua-b-hananyah» firstLiable secondLiable → (comparison firstLiable secondLiable pending ↔ ¬pending) := by
  unfold report comparison at *
  grind

theorem noBlanketInference (firstLiable : Prop) (secondLiable : Prop) (pending : Prop) : report «rabbi-yehoshua-b-hananyah» firstLiable secondLiable → comparison firstLiable secondLiable pending → ¬pending ∧ ¬(firstLiable → secondLiable) := by
  unfold report comparison at *
  grind

end Talmud.OpposedMistakeCases
