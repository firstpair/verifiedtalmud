import VerifiedTalmud.Catalog

namespace Talmud.MealMarkers
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:1:2.
MODELING: Compare the two explanations of Samuel’s start and end, using half-open intervals and ordered events. -/

def early (p : Person) (plan : Nat) (olive : Nat) (point : Nat) := p=«shmuel-(amora)» ∧ plan≤point ∧ point<olive

def late (p : Person) (olive : Nat) (finish : Nat) (point : Nat) := p=«shmuel-(amora)» ∧ olive≤point ∧ point<finish

theorem noOverlap (plan : Nat) (olive : Nat) (finish : Nat) (point : Nat) : early «shmuel-(amora)» plan olive point → ¬late «shmuel-(amora)» olive finish point := by
  unfold early late at *
  grind

theorem coverage (plan : Nat) (olive : Nat) (finish : Nat) (point : Nat) : plan≤olive → olive≤finish → (early «shmuel-(amora)» plan olive point ∨ late «shmuel-(amora)» olive finish point ↔ plan≤point ∧ point<finish) := by
  unfold early late at *
  grind

end Talmud.MealMarkers
