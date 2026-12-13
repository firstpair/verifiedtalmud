import VerifiedTalmud.Catalog

namespace Talmud.CarobVisibility
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:3:1–5.
MODELING: Apply the visibility practice reported by Gamliel to the later three-group example. Encode the groups in order as zero, one and two. Include self-coverage. Keep the alternative town-wide report separate. -/

def sees (p : Person) (x y : Nat) :=
  p = «rabban-gamliel» ∧ x ≤ y+1 ∧ y ≤ x+1

theorem direction (x y : Nat) :
    sees «rabban-gamliel» x y ↔ sees «rabban-gamliel» y x := by
  simp [sees]
  <;> omega

theorem soleCenter (x : Nat) :
    (∀ y ≤ 2, sees «rabban-gamliel» x y) ↔ x = 1 := by
  constructor
  · intro h
    have a := h 0 (by decide)
    have b := h 2 (by decide)
    simp [sees] at *
    omega
  · rintro rfl y h
    simp [sees]
    <;> omega

theorem cannotChain :
    ¬∀ x y z : Nat, x ≤ 2 → y ≤ 2 → z ≤ 2 →
      sees «rabban-gamliel» x y → sees «rabban-gamliel» y z → sees «rabban-gamliel» x z := by
  intro h
  have := h 0 1 2 (by decide) (by decide) (by decide)
  simp [sees] at this

theorem extraPairs (x y : Nat) (a : x ≤ 2) (b : y ≤ 2) :
    ¬sees «rabban-gamliel» x y ↔ x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 0 := by
  simp [sees]
  <;> omega

end Talmud.CarobVisibility
