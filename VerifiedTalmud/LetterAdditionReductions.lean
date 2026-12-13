import VerifiedTalmud.Catalog

namespace Talmud.LetterAdditionReductions
open Catalog

/- SOURCE: Sanhedrin 29a:35–36.
MODELING: Use the two wordplays in the English explanation, keeping the half cubit fixed in both readings. Length variables count half-cubits, curtains count individual pieces. -/

def lengthCase (p : Person) (initialCubits : Nat) (finalCubits : Nat) := p=«rav-mesharshiya» ∧ initialCubits=2*200+1 ∧ finalCubits=2*2+1

def curtainCase (p : Person) (initialCurtains : Nat) (finalCurtains : Nat) := p=«rav-ashi» ∧ initialCurtains=12 ∧ finalCurtains=11

theorem integralLengthLoss (initialCubits : Nat) (finalCubits : Nat) : lengthCase «rav-mesharshiya» initialCubits finalCubits → initialCubits-finalCubits=2*198 := by
  unfold lengthCase at *
  grind

theorem differentProportionalEffects (initialCubits : Nat) (finalCubits : Nat) (initialCurtains : Nat) (finalCurtains : Nat) : lengthCase «rav-mesharshiya» initialCubits finalCubits → curtainCase «rav-ashi» initialCurtains finalCurtains → 2*finalCubits<initialCubits ∧ initialCurtains<2*finalCurtains := by
  unfold lengthCase curtainCase at *
  grind

end Talmud.LetterAdditionReductions
