import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6b:6-8. The discussion supports Rav Huna’s fixed-place teaching by Abraham’s return and the interpretation of standing as prayer.
MODEL: A pair of visits counts as evidence when the prior standing counts as prayer and the places match. Use abstract location identifiers. The test concerns recurrence only.
-/
namespace Talmud.AbrahamPrayerPlaceEvidence
open Catalog

def test (v w : Person) (s : Prop) (x y : Nat) := v=«rav-huna» ∧ w=«abraham» ∧ (s ∧ x=y)

theorem criterion (s t : Prop) (x y z : Nat) (h : test «rav-huna» «abraham» s x y) (p : test «rav-huna» «abraham» t y z) :
    test «rav-huna» «abraham» (s ∧ t) x z ∧ ¬(x≠z) := by
  simp [test,«rav-huna»,«abraham»] at * <;> grind

theorem boundary (s : Prop) (x y : Nat) :
    test «rav-huna» «abraham» True x y ∧ ¬test «rav-huna» «abraham» s x y ↔ x=y ∧ ¬s := by
  simp [test,«rav-huna»,«abraham»] at * <;> grind

end Talmud.AbrahamPrayerPlaceEvidence
