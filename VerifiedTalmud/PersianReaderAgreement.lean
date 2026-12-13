import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 19b:8. Rav Pappa has two separate unprompted readings of a Persian instrument before collection.
MODEL: Test agreement on a monetary amount as the criterion of clarification in this reconstruction. Assume the required circumstances and at least one accurate reading for the reliability implication. The narrative itself supplies no guarantee of accuracy.
-/
namespace Talmud.PersianReaderAgreement
open Catalog

def test (v : Person) (a b c : Nat) := v=«rav-pappa» ∧ (a=b ∧ b=c)

theorem criterion (a b c x : Nat) (q : test «rav-pappa» a b c) (p : a=x ∨ b=x) :
    c=x ∧ ¬test «rav-pappa» a b (x+1) := by
  simp [test] at * <;> grind

theorem boundary (a b c x y : Nat) (q : test «rav-pappa» a b c) :
    test «rav-pappa» (a+x) (b+y) (c+x) ↔ x=y := by
  simp [test] at * <;> grind

end Talmud.PersianReaderAgreement
