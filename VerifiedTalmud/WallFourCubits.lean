import VerifiedTalmud.Catalog
/-! 22b:2–4. SOURCE Rava on replacement. DISPUTE compare the stated scopes of Rav and Oshaya before reconciling them by age of the town. -/
namespace Talmud.WallFourCubits
open Catalog

def clearance (view : Person) (garden : Prop) (distance : Nat) :=
  4 ≤ distance ∨ (view = «rav» ∧ ¬ garden)

theorem separation (g : Prop) (d : Nat) :
    clearance «rav» g d ∧ ¬ clearance «rabbi-oshaya» g d ↔ ¬ g ∧ d < 4 := by
  have n : «rabbi-oshaya» ≠ «rav» := by decide
  simp [clearance,n]
  grind

theorem minimumAddition (d k : Nat) (g : Prop) :
    clearance «rabbi-oshaya» g (d+k) ↔ 4-d ≤ k := by
  have n : «rabbi-oshaya» ≠ «rav» := by decide
  simp [clearance,n]
  omega

theorem restoration (d : Nat) (h : d < 4) : clearance «rav» True (d + (4-d)) ∧ ¬ clearance «rav» True d := by
  simp [clearance]
  omega

end Talmud.WallFourCubits
