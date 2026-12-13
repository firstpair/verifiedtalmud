import VerifiedTalmud.Catalog

namespace Talmud.FreightOverloadBands
open Catalog

/- SOURCE: Bava Metzia 80b:2.
MODELING: Use half-kor units for the three vessel thresholds and assume an addition at or above the stated amount counts. Do not compare the separate porter rule. -/

def boat (extra : Nat) := 1≤extra

def ship (extra : Nat) := 2≤extra

def large (extra : Nat) := 6≤extra

theorem smallCraftAlone (extra : Nat) : boat extra ∧ ¬ship extra ∧ ¬large extra ↔ extra=1 := by
  unfold boat ship large at *
  grind

theorem intermediateRange (extra : Nat) : boat extra ∧ ship extra ∧ ¬large extra ↔ 2≤extra ∧ extra≤5 := by
  unfold boat ship large at *
  grind

end Talmud.FreightOverloadBands
