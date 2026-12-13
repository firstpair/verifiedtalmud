import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:8:3-4. Rabbi Crispus transmits Rabbi Hanania ben Gamliel’s assignment of the burden to the claimant.
MODEL: Let a select the claimant and x and y denote the two presentations of proof. Test just satisfaction of the burden, not the judgment or weight of evidence.
-/
namespace Talmud.ClaimantBurdenReversal
open Catalog

def test (v w : Person) (a x y : Prop) := v=«rebbi-crispus» ∧ w=«rabbi-hananiah-b-gamaliel» ∧ ((a ∧ x) ∨ (¬a ∧ y))

theorem criterion (a x y : Prop) :
    (test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» a x y ↔ test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» (¬a) x y) ↔ (x ↔ y) := by
  simp [test,«rebbi-crispus»,«rabbi-hananiah-b-gamaliel»] at * <;> grind

theorem boundary (a x y : Prop) (q : test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» a x y) :
    test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» (¬a) y x ∧ (¬test «rebbi-crispus» «rabbi-hananiah-b-gamaliel» a y x ↔ ¬(x ∧ y)) := by
  simp [test,«rebbi-crispus»,«rabbi-hananiah-b-gamaliel»] at * <;> grind

end Talmud.ClaimantBurdenReversal
