import VerifiedTalmud.Catalog
/-! SOURCE Keritot 21a:15–17. DISPUTE Entry versus removal of the food classification. MODELING Within the stated fitness conditions, human suitability implies suitability for a dog. -/
namespace Talmud.FoodPersistence
open Catalog

def state (p : Person) (before human dog : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ (human ∨ (before ∧ dog))
theorem memory (h d : Prop) :
    state «rabbi-shimon-b-lakish» True h d ∧ ¬state «rabbi-shimon-b-lakish» False h d ↔ d ∧ ¬h := by
  simp only [state,true_and,false_and]
  grind
theorem stable (b h d : Prop) : state «rabbi-shimon-b-lakish» (state «rabbi-shimon-b-lakish» b h d) h d ↔ state «rabbi-shimon-b-lakish» b h d := by
  simp only [state,true_and]
  grind
theorem loss (h d : Prop) (k : h → d) :
    ¬state «rabbi-shimon-b-lakish» True h d ↔ ¬d := by
  simp only [state,true_and]
  grind

end Talmud.FoodPersistence
