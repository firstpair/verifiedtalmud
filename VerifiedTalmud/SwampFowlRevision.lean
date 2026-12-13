import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 62b:7. Rav Pappa distinguishes male and female swamp fowl while Merimar cites observation against the female exception.
MODEL: For a collection consisting only of the two named kinds, count m males and f females. Require each case to qualify separately. Retain the male exclusion under the revised reading.
-/
namespace Talmud.SwampFowlRevision
open Catalog

def test (v : Person) (u : Prop) (m f : Nat) := v=«rav-pappa» ∧ (m=0 ∧ (u → f=0))

theorem criterion (m f : Nat) :
    test «rav-pappa» False m f ∧ ¬test «rav-pappa» True m f ↔ m=0 ∧ 0<f := by
  simp [test] at * <;> grind

theorem boundary (m f k : Nat) (h : test «rav-pappa» False m f) :
    test «rav-pappa» True m (f-k) ↔ m+f≤k := by
  simp [test] at * <;> omega

end Talmud.SwampFowlRevision
