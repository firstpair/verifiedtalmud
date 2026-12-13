import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:8:4. Rav's concluding majority test for a partition.
MODEL: Strict comparison only, holding the disputed gap range fixed. Repairs convert open length into standing length.
-/
namespace Talmud.StandingMajority
open Catalog

def majority (v : Person) (standing gap : Nat) :=
  v=«rav» ∧ gap<standing

theorem repair (s g r : Nat) (h : r≤g) :
    majority «rav» (s+r) (g-r) ↔ g<s+2*r := by
  simp [majority]; omega

theorem minimum (s g : Nat) (h : s≤g) (u : 0<g) :
    let r := (g-s)/2+1; r≤g ∧ majority «rav» (s+r) (g-r) ∧ ¬majority «rav» (s+(r-1)) (g-(r-1)) := by
  simp [majority]; omega

end Talmud.StandingMajority
