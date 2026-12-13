import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 9a:17. Hilkiya's exclusion argument at 9a:15–16 and the Gemara's overlooked reversal.
MODEL: Focus on the paired candidate (bull and goat). Forgetting assigned roles loses a distinction.
-/
namespace Talmud.ReversedOfferings
open Catalog

inductive Kind where | burnt | sin
open Kind

def sameAnimals (v : Person) (bull goat : Kind) :=
  v = «rav-hilkiya-from-hagronya» ∧ bull ≠ goat

theorem alternatives (b g : Kind) :
    sameAnimals «rav-hilkiya-from-hagronya» b g ↔
      (b = burnt ∧ g = sin) ∨ (b = sin ∧ g = burnt) := by
  cases b <;> cases g <;> simp [sameAnimals]

theorem escape (b g : Kind) (h : sameAnimals «rav-hilkiya-from-hagronya» b g)
    (e : ¬ (b = burnt ∧ g = sin)) : b = sin ∧ g = burnt := by
  exact ((alternatives b g).mp h).resolve_left e

end Talmud.ReversedOfferings
