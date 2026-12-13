import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113a:10. The Gemara reconciles Rav Huna’s abbreviated order with the longer sequence by a prior rinse at the butcher.
MODEL: Assume salting between the pre-rinse and final rinse. A rinse at either of two pre-salting stages counts but a later one cannot replace it.
-/
namespace Talmud.ButcherRinseAccounting
open Catalog

def test (v : Person) (b r f : Prop) := v=«rav-huna» ∧ ((b ∨ r) ∧ f)

theorem criterion (b f : Prop) :
    test «rav-huna» b True f ∧ ¬test «rav-huna» b False f ↔ f ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b r f : Prop) (h : test «rav-huna» b r f) :
    ¬test «rav-huna» b False f ∧ ¬test «rav-huna» False r f ↔ False := by
  simp [test] at * <;> grind

end Talmud.ButcherRinseAccounting
