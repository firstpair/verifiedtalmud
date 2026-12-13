import VerifiedTalmud.Catalog

namespace Talmud.SpeciesExtensions
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 1:3:1.
MODELING: Number the six enumerated pairs in order from zero. Compare the initial three examples with Aqiva’s expanded list. Lack of a listing does not imply a prohibition. -/

def listed (p : Option Person) (k : Nat) :=
  k<3 ∨ (p=some Person.akiva ∧ k<6)

theorem added (k : Nat) : (listed (some Person.akiva) k ∧ ¬listed none k) ↔ ∃ j, listed none j ∧ k=j+3 := by
  simp [listed]
  constructor
  · intro h; exact ⟨k-3, by omega⟩
  · rintro ⟨j,h⟩; omega

theorem twice (k : Nat) : ¬listed (some Person.akiva) (k+3+3) := by
  unfold listed at *
  grind

end Talmud.SpeciesExtensions
