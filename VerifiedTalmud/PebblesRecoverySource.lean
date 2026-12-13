import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 3b:8-12. Rava leaves recovery source open while Rav Pappa treats full access to assets as clear.
MODEL: Assume a payable private-domain case, loss twice the assessed half and sufficient general assets. Compare the possible animal-value cap with unrestricted half damages.
-/
namespace Talmud.PebblesRecoverySource
open Catalog

def test (v : Person) (h a x : Nat) := v=«rava» ∧ (x=min h a ∨ x=h) ∨ v=«rav-pappa» ∧ x=h

theorem criterion (h a x : Nat) :
    test «rava» h a x ∧ ¬test «rav-pappa» h a x ↔ x=a ∧ a<h := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (h a x y : Nat) (q : test «rava» h a x) (k : test «rav-pappa» h a y) :
    x≤y ∧ y-x≤h-a := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

end Talmud.PebblesRecoverySource
