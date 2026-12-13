import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 17a:6-7. Huna is identified with Sabbath onset by the sealed opening precedent. The other account looks to current residents.
MODEL: Compare caravan status at a three-person threshold, leaving the permitted area unspecified.
-/
namespace Talmud.CaravanOpeningStatus
open Catalog

def test (v : Person) (dynamic : Prop) (initial current : Nat) := v=«rav-huna» ∧ (dynamic ∧ 3≤current ∨ ¬dynamic ∧ 3≤initial)

theorem criterion (i c : Nat) :
    test «rav-huna» False i c ∧ ¬test «rav-huna» True i c ↔ c<3 ∧ 3≤i := by
  simp [test] at * <;> grind

theorem boundary (i c : Nat) (_p : i<3) (k : Nat) :
    test «rav-huna» True i (c+k) ∧ ¬test «rav-huna» False i (c+k) ↔ 3-c≤k := by
  simp [test] at * <;> grind

end Talmud.CaravanOpeningStatus
