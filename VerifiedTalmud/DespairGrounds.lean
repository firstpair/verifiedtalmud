import VerifiedTalmud.Catalog

namespace Talmud.DespairGrounds
open Catalog

/- SOURCE: Bava Metzia 24a:5.
MODELING: Shimon ben Elazar’s two classes of examples as evidence of despair. Keep the further question of who constitutes a crowd open. -/

def presume (p : Person) (peril : Prop) (crowd : Prop) (despair : Prop) := p=«rabbi-shimon-b-elazar» ∧ (peril ∨ crowd → despair)

def transfer (despair : Prop) (keep : Prop) := despair → keep

theorem combinedGrounds (peril : Prop) (crowd : Prop) (despair : Prop) (keep : Prop) : presume «rabbi-shimon-b-elazar» peril crowd despair → transfer despair keep → ¬keep → ¬peril ∧ ¬crowd := by
  unfold presume transfer at *
  grind

theorem contestedInference (peril : Prop) (crowd : Prop) (despair : Prop) (keep : Prop) : crowd → ¬keep → (presume «rabbi-shimon-b-elazar» peril crowd despair ↔ ¬transfer despair keep) := by
  unfold presume transfer at *
  grind

end Talmud.DespairGrounds
