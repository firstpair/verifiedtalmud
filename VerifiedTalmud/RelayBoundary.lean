import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:2:1. Judah allows relay beyond the owner’s range. The response imposes the owner’s limit.
MODEL: Straight route with given cumulative reach and valid local legs. Hold the transfer conditions in §3 fixed.
-/
namespace Talmud.RelayBoundary
open Catalog

def reachable (v : Person) (reach dest : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ dest≤reach

theorem difference (r bound : Nat) :
    (∃ d, reachable «rabbi-yehudah-b-ilai» r d ∧ bound<d) ↔ bound<r := by
  constructor
  · rintro ⟨d,⟨_,a⟩,h⟩; omega
  · intro h; exact ⟨r,⟨rfl,Nat.le_refl r⟩,h⟩

theorem lastLeg (r k d : Nat) :
    reachable «rabbi-yehudah-b-ilai» (r+k) d ↔ d-r≤k := by
  simp [reachable]; omega

end Talmud.RelayBoundary
