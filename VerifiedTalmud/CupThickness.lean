import VerifiedTalmud.Catalog
/-! 21a:2. MEASURES Abaye gives three pairs of capacity and material weight. No rule is extrapolated to other cups. -/
namespace Talmud.CupThickness
open Catalog

def specimen (p : Person) (tiberian : Bool) (capacity weight : Nat) :=
  p = «abaye» ∧ ((tiberian = false ∧ ((capacity = 1 ∧ weight = 100) ∨
    (capacity = 2 ∧ weight = 200))) ∨ (tiberian = true ∧ capacity = 2 ∧ weight = 100))

theorem equalWeight (x y w : Nat) :
    (specimen «abaye» false x w ∧ specimen «abaye» true y w) ↔ x = 1 ∧ y = 2 ∧ w = 100 := by
  simp [specimen]; omega

theorem equalSize (l x y : Nat) (a : specimen «abaye» false l x) (b : specimen «abaye» true l y) :
    x = 2*y ∧ l = 2 := by simp [specimen] at a b; omega

theorem identify (kind : Bool) (l w : Nat) (h : specimen «abaye» kind l w) :
    kind = true ↔ w < 100*l := by cases kind <;> simp [specimen] at * <;> omega

end Talmud.CupThickness
