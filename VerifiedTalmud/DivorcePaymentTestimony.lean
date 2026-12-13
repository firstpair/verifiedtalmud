import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 88b:17. The testimony cited by Rav Idi bar Avin alleges both divorce and payment of the marriage contract.
MODEL: The assigned fragment ends at the allegation. Model full discharge versus mere partial payment in integral units, leaving both the later challenge and the identification of the reporter open.
-/
namespace Talmud.DivorcePaymentTestimony
open Catalog

def test (d : Prop) (x y : Nat) := d ∧ x≤y

theorem criterion (d : Prop) (x y k : Nat) :
    test d x (y+k) ∧ ¬test d x y ↔ d ∧ y<x ∧ x-y≤k := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (x y : Nat) :
    ¬test d x y ∧ test True x y ↔ ¬d ∧ x≤y := by
  simp [test] at * <;> grind

end Talmud.DivorcePaymentTestimony
