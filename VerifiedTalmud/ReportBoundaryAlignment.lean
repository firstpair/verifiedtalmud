import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 57a:6-7. Rav Pappa explains a possible alignment of the reports absent Rabbi Abbahu’s testimony of agreement.
MODEL: Test the counterfactual placing disagreement among the authorities at a shared endpoint only in the absence of that testimony.
-/
namespace Talmud.ReportBoundaryAlignment
open Catalog

def test (v w : Person) (t : Prop) (a b : Nat) := v=«rav-pappa» ∧ w=«rabbi-abahu» ∧ (¬t ∧ a=b)

theorem criterion (t : Prop) (a b : Nat) (h : test «rav-pappa» «rabbi-abahu» t a b) :
    ¬test «rav-pappa» «rabbi-abahu» True b a ∧ (test «rav-pappa» «rabbi-abahu» t a (b+1) → False) := by
  simp [test,«rav-pappa»,«rabbi-abahu»] at * <;> grind

theorem boundary (t : Prop) (a b x y : Nat) (q : test «rav-pappa» «rabbi-abahu» t a b) :
    test «rav-pappa» «rabbi-abahu» t (a+x) (b+y) ↔ x=y := by
  simp [test,«rav-pappa»,«rabbi-abahu»] at * <;> grind

end Talmud.ReportBoundaryAlignment
