import VerifiedTalmud.Catalog

namespace Talmud.OutsideFruit
open Catalog

/- SOURCE: Kiddushin 38b:8–11.
MODELING: Ulla contrasts buying doubtful orla and diverse kinds abroad. Use seen to mean seeing another pick and exclude personal picking from both permissions. -/

def outsideFruit (p : Person) (orla : Prop) (seen : Prop) (own : Prop) := p=«ulla» ∧ (¬own ∧ (orla → ¬seen))

theorem criterion (seen : Prop) (own : Prop) : outsideFruit «ulla» False seen own ∧ ¬outsideFruit «ulla» True seen own ↔ seen ∧ ¬own := by
  unfold outsideFruit at *
  grind

theorem consequence (seen : Prop) (own : Prop) : (outsideFruit «ulla» True seen own ↔ outsideFruit «ulla» False seen own) ↔ ¬seen ∨ own := by
  unfold outsideFruit at *
  grind

end Talmud.OutsideFruit
