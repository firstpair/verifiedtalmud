import VerifiedTalmud.Catalog

namespace Talmud.VariableMeasure
open Catalog

/- SOURCE: Bava Kamma 61b:5–6.
MODELING: Interpret Rabba bar Avuha’s variable measure as two possible exemption distances ordered by height, without assigning values or a physical law. -/

def first (p : Person) (distance : Nat) (smallLimit : Nat) := p=«rabbah-b-avuha» ∧ smallLimit≤distance

def second (distance : Nat) (largeLimit : Nat) := largeLimit≤distance

theorem intermediateCase (distance : Nat) (smallLimit : Nat) (largeLimit : Nat) : first «rabbah-b-avuha» distance smallLimit ∧ ¬second distance largeLimit ↔ smallLimit≤distance ∧ distance<largeLimit := by
  unfold first second at *
  grind

theorem orderedExemptions (distance : Nat) (smallLimit : Nat) (largeLimit : Nat) : smallLimit≤largeLimit → second distance largeLimit → first «rabbah-b-avuha» distance smallLimit := by
  unfold first second at *
  grind

end Talmud.VariableMeasure
