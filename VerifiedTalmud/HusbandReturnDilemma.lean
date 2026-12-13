import VerifiedTalmud.Catalog

namespace Talmud.HusbandReturnDilemma
open Catalog

/- SOURCE: Ketubot 84a:7–8.
MODELING: Isolate the objections to Yohanan ben Berokah's reported return with a price adjustment. They are provisional conditionals rather than the subsequent resolution. -/

def report (p : Person) (returns : Prop) (value : Prop) := p=«rabbi-yohanan-b-berokah» ∧ returns ∧ value

def objections (torah : Prop) (returns : Prop) (value : Prop) := (torah → ¬returns) ∧ (¬torah → ¬value)

theorem neitherClassificationWorks (torah : Prop) (returns : Prop) (value : Prop) : report «rabbi-yohanan-b-berokah» returns value → ¬objections torah returns value := by
  unfold report objections at *
  grind

theorem repairNeedsTheRightException (torah : Prop) (returns : Prop) (value : Prop) : report «rabbi-yohanan-b-berokah» returns value → ((torah → ¬returns) ↔ ¬torah) ∧ ((¬torah → ¬value) ↔ torah) := by
  unfold report at *
  grind

end Talmud.HusbandReturnDilemma
