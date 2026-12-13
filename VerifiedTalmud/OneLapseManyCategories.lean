import VerifiedTalmud.Catalog

namespace Talmud.OneLapseManyCategories
open Catalog

/- SOURCE: Keritot 2b:1–2.
MODELING: Model Johanan's category-wise counting within one lapse and the explicit parallel of forty less one Sabbath categories. Each distinct category is counted once. -/

def separate (p : Person) (categories : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ total=categories

def single (categories : Nat) (total : Nat) := 0<categories ∧ total=1

theorem collapseCriterion (categories : Nat) (total : Nat) : separate «rabbi-yochanan-b-napacha» categories total → (single categories total ↔ categories=1) := by
  unfold separate single at *
  grind

theorem sabbathParallel (categories : Nat) (total : Nat) : separate «rabbi-yochanan-b-napacha» categories total → categories+1=40 → total-1=38 ∧ ¬single categories total := by
  unfold separate single at *
  grind

end Talmud.OneLapseManyCategories
