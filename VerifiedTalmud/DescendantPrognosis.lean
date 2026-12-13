import VerifiedTalmud.Catalog

namespace Talmud.DescendantPrognosis
open Catalog

/- SOURCE: Sanhedrin 101b:8–9.
MODELING: Use distinct personal identifiers to track the mistake illustrated for Nebat and Ahithophel. The royal descendant can be more than one generation removed. -/

def interpretation (p : Person) (observer : Nat) (descendant : Nat) (king : Nat) := p=«achitofel» ∧ observer≠descendant ∧ king=descendant

def selfPrediction (observer : Nat) (king : Nat) := king=observer

theorem misidentifiedSubject (observer : Nat) (descendant : Nat) (king : Nat) : interpretation «achitofel» observer descendant king → ¬selfPrediction observer king := by
  unfold interpretation selfPrediction at *
  grind

theorem conditionForReconciliation (observer : Nat) (descendant : Nat) (king : Nat) : king=descendant → selfPrediction observer king → observer=descendant ∧ ¬interpretation «achitofel» observer descendant king := by
  unfold interpretation selfPrediction at *
  grind

end Talmud.DescendantPrognosis
