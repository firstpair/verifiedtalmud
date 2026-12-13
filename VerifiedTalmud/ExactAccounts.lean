import VerifiedTalmud.Catalog

namespace Talmud.ExactAccounts
open Catalog

/- SOURCE: Bava Metzia 75a:7–8.
MODELING: Count the four listed heads for strict accounting as distinct issues across contexts. Hillel’s added interest concern is a fifth, not a simultaneous verdict. -/

def standard (p : Person) (baseCount : Nat) := p=«shmuel-(amora)» ∧ baseCount=4

def expanded (p : Person) (baseCount : Nat) (additional : Nat) := p=Person.hillel ∧ additional=baseCount+1

theorem extraHead (baseCount : Nat) (additional : Nat) : standard «shmuel-(amora)» baseCount → expanded Person.hillel baseCount additional → additional=5 ∧ baseCount<additional := by
  unfold standard expanded at *
  grind

theorem residualInventory (baseCount : Nat) (additional : Nat) : standard «shmuel-(amora)» baseCount → expanded Person.hillel baseCount additional → (additional-1)=(baseCount-1)+1 := by
  unfold standard expanded at *
  grind

end Talmud.ExactAccounts
