import VerifiedTalmud.Catalog

namespace Talmud.MyrtlePriority
open Catalog
set_option autoImplicit false

/- A common fragrance value and an additional nonnegative use value
   express the comparison, not a prescribed numerical scale. -/
def challenge (host guest : Person) (scent useValue : Nat) :=
  host = «rav-huna-b-rav-ika» ∧ guest = «rav-pappa» ∧ scent < scent+useValue

theorem strict_preference (s u : Nat) :
    challenge «rav-huna-b-rav-ika» «rav-pappa» s u ↔ 0 < u := by
  simp [challenge]

theorem no_reversal (s u : Nat) :
    ¬(s + u < s) ∧ (¬challenge «rav-huna-b-rav-ika» «rav-pappa» s u ↔ u = 0) := by
  rw [strict_preference]
  omega

theorem unequal_scent (oil myrtle bonus : Nat) :
    (myrtle < oil+bonus) ↔ (oil > myrtle ∨ myrtle-oil < bonus) := by omega

end Talmud.MyrtlePriority
