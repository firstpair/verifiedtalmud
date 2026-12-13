import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 27b:9. Akiva reads two thousand as a Sabbath boundary. Eliezer son of Yose the Galilean assigns a further two thousand to cultivation in the English reading.
MODEL: Distinguish land assignment from a travel limit. Measure outward along one radius only.
-/
namespace Talmud.LeviticalBelts
open Catalog

def allocated (v : Person) (d : Nat) :=
  d≤1000 ∨ (v=«rabbi-eliezer-b-r-yose-hagelili» ∧ d≤3000)

theorem extra (d : Nat) :
    (allocated «rabbi-eliezer-b-r-yose-hagelili» d ∧ ¬allocated «rabbi-akiva» d) ↔
      1000<d ∧ d≤3000 := by
  simp [allocated,«rabbi-akiva»,«rabbi-eliezer-b-r-yose-hagelili»]; omega

theorem beyond (d : Nat) :
    (allocated «rabbi-eliezer-b-r-yose-hagelili» d ∧ 2000<d) ↔
      ∃ n, 0<n ∧ n≤1000 ∧ d=2000+n := by
  simp [allocated]
  constructor
  · intro h; exact ⟨d-2000,by omega⟩
  · rintro ⟨n,h⟩; omega

end Talmud.LeviticalBelts
