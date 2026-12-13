import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 106a:2-4. Huna assigns an exact sixth to the lower range, Yehuda to the upper.
MODEL: Absolute deviation in equal units from a positive stipulated area, using the marked-boundary case.
-/
namespace Talmud.ExactLandSixth
open Catalog

def adjust (v : Person) (area diff : Nat) :=
  area<6*diff ∨ (v=«rav-yehudah-b-yechezkel» ∧ area=6*diff)

theorem separation (a d : Nat) :
    adjust «rav-yehudah-b-yechezkel» a d ∧ ¬ adjust «rav-huna» a d ↔ a=6*d := by
  simp [adjust,«rav-yehudah-b-yechezkel»,«rav-huna»]; omega

theorem resolution (a : Nat) :
    (∃ d, adjust «rav-yehudah-b-yechezkel» a d ∧ ¬adjust «rav-huna» a d) ↔ a%6=0 := by
  simp only [separation]; constructor
  · rintro ⟨d,h⟩; omega
  · intro h; exact ⟨a/6,by omega⟩

end Talmud.ExactLandSixth
