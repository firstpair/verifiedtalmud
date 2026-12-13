import VerifiedTalmud.Catalog

namespace Talmud.ArroganceMovement
open Catalog

/- SOURCE: Kiddushin 49b:5–7.
MODELING: Distinguish first arrival in Babylonia from eventual allocation to Elam in the answer to Rabbi Yohanan's passage. Model transfer from Babylonia as Elam's only source. The single residual unit belongs to the rest of the world, with no fixed share for Babylonia. -/

def transfer (p : Person) (initial : Nat) (retained : Nat) (moved : Nat) (elam : Nat) (elsewhere : Nat) := p=«rabbi-yochanan-b-napacha» ∧ initial+elsewhere=10 ∧ retained+moved=initial ∧ elam=moved ∧ elam=9

theorem residualShare (initial : Nat) (retained : Nat) (moved : Nat) (elam : Nat) (elsewhere : Nat) : transfer «rabbi-yochanan-b-napacha» initial retained moved elam elsewhere → (initial=9 ∨ initial=10) ∧ retained+elsewhere=1 := by
  unfold transfer at *
  grind

theorem completeDeparture (initial : Nat) (retained : Nat) (moved : Nat) (elam : Nat) (elsewhere : Nat) : transfer «rabbi-yochanan-b-napacha» initial retained moved elam elsewhere → (retained=0 ↔ initial=9 ∧ elsewhere=1) := by
  unfold transfer at *
  grind

end Talmud.ArroganceMovement
