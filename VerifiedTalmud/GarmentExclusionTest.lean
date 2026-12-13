import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 62b:13-17. The garment defeats the proposed carcass criterion unless that restriction is confined to living things.
MODEL: Hold movability, ownership and intrinsic value fixed. Let a mark an animal and c the specified carcass impurity. The two flags test either universal or animal-only application, with no conclusion on the ultimate law of birds.
-/
namespace Talmud.GarmentExclusionTest
open Catalog

def test (a c restricted : Prop) := c ∨ (restricted ∧ ¬a)

theorem criterion (a c : Prop) :
    test a c True ∧ ¬test a c False ↔ ¬a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) :
    (test True c True ↔ test True c False) ∧ (¬test True c True ↔ ¬c) := by
  simp [test] at * <;> grind

end Talmud.GarmentExclusionTest
