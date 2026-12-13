import VerifiedTalmud.Catalog

namespace Talmud.DippedBread
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:14.
MODELING: Use Akiva’s combined quantity and compare the qualifying demand for wine alone to reach an olive. Measures are commensurate. -/

def combined (p : Person) (bread : Nat) (wine : Nat) (olive : Nat) := p=Person.akiva ∧ olive≤bread+wine

def wineOnly (wine : Nat) (olive : Nat) := olive≤wine

theorem extraReach (bread : Nat) (wine : Nat) (olive : Nat) : ¬wineOnly wine olive → (combined Person.akiva bread wine olive ↔ olive-wine≤bread) := by
  unfold combined wineOnly at *
  grind

theorem lastIncrement (bread : Nat) (wine : Nat) (olive : Nat) : ¬combined Person.akiva bread wine olive ∧ combined Person.akiva (bread+1) wine olive ↔ bread+wine+1=olive := by
  unfold combined at *
  grind

end Talmud.DippedBread
