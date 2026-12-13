import VerifiedTalmud.Catalog

namespace Talmud.IdolThresholds
open Catalog

/- SOURCE: Shabbat 83b:3–4.
MODELING: Use the two impurity comparisons in the question refined by Rav Yosef. Exclude the separate prohibition issue. -/

def framing (p : Person) (amount : Nat) (olive : Nat) := p=«rav-yosef-b-chiyya» ∧ amount<olive

def first (amount : Nat) (lentil : Nat) := lentil≤amount

def second (amount : Nat) (olive : Nat) := olive≤amount

theorem contestedRange (amount : Nat) (lentil : Nat) (olive : Nat) : lentil≤olive → (¬(first amount lentil ↔ second amount olive) ↔ lentil≤amount ∧ framing «rav-yosef-b-chiyya» amount olive) := by
  unfold framing first second at *
  grind

theorem smallestWitness (lentil : Nat) (olive : Nat) : first lentil lentil ∧ framing «rav-yosef-b-chiyya» lentil olive ↔ lentil<olive := by
  unfold framing first at *
  grind

end Talmud.IdolThresholds
