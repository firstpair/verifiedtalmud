import VerifiedTalmud.Catalog

namespace Talmud.RulingAge
open Catalog
set_option autoImplicit false

/- Reconstruct the answer as an exception to an age screen. -/
def fits (p : Person) (years : Nat) (equal : Prop) :=
  p = «rabbah-b-nachmani» ∧ (40 ≤ years ∨ equal)

theorem forced_answer (y : Nat) (equal : Prop) (h : y < 40) :
    fits «rabbah-b-nachmani» y equal ↔ equal := by
  simp [fits, Nat.not_le.mpr h]

theorem distinction (y : Nat) :
    (fits «rabbah-b-nachmani» y True ∧ ¬fits «rabbah-b-nachmani» y False) ↔ y < 40 := by
  simp [fits]

end Talmud.RulingAge
