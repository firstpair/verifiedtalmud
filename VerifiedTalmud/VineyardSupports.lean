import VerifiedTalmud.Catalog

namespace Talmud.VineyardSupports
open Catalog

/- SOURCE: Bava Batra 69a:9.
MODELING: Compare Meir’s readiness test with the Rabbis’ actual positioning of vineyard reeds. Test exclusion for lack of preparation separately. -/

def vineyardSupports (p : Person) (trimmed : Prop) (setUp : Prop) := p=«rabbi-meir» ∧ (¬trimmed ∧ setUp)

theorem criterion (trimmed : Prop) (setUp : Prop) (h : setUp → trimmed) : ¬vineyardSupports «rabbi-meir» trimmed setUp := by
  unfold vineyardSupports at *
  grind

theorem consequence (trimmed : Prop) (setUp : Prop) (h : setUp → trimmed) : (¬vineyardSupports «rabbi-meir» trimmed setUp ∧ ¬(¬trimmed ↔ ¬setUp)) ↔ trimmed ∧ ¬setUp := by
  unfold vineyardSupports at *
  grind

end Talmud.VineyardSupports
