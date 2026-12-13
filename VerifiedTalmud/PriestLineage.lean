import VerifiedTalmud.Catalog

namespace Talmud.PriestLineage
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:13:1–2.
MODELING: Model the proposed correction of Johanan’s statement. The divorce already bars priestly marriage for the mother. Distinguish a fresh restriction on heave from an inherited marriage disability in the daughter. -/

def view (p : Person) (mother daughter food : Prop) :=
 p=«rabbi-yochanan-b-napacha» ∧ mother ∧ ¬daughter ∧ food

theorem transfer (m d f : Prop) (h : view «rabbi-yochanan-b-napacha» m d f) : ¬(m → d) := by
  unfold view at *
  grind

theorem newEffect (m d f priorMarriage priorFood : Prop) (h : view «rabbi-yochanan-b-napacha» m d f) (k : priorMarriage) (j : ¬priorFood) : (priorMarriage ↔ m) ∧ ¬(priorFood ↔ f) ∧ ¬d := by
  unfold view at *
  grind

end Talmud.PriestLineage
