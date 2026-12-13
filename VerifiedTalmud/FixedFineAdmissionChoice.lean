import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 38b:6. Rav Pappa explains the competing claim reconstructions in Rabbi Yohanan’s report.
MODEL: Assume a positive fixed fine f and variable compensation c collectible on admission. Compare remaining exposure under the fine alone and under the combined demand. No prediction of the claimant’s conduct.
-/
namespace Talmud.FixedFineAdmissionChoice
open Catalog

def test (v w : Person) (b : Prop) (f c p : Nat) := v=«rav-pappa» ∧ w=«rabbi-yochanan-b-napacha» ∧ (0<f ∧ ((b ∧ p=c) ∨ (¬b ∧ p=0)))

theorem criterion (f c p q : Nat) (h : test «rav-pappa» «rabbi-yochanan-b-napacha» True f c p) (k : test «rav-pappa» «rabbi-yochanan-b-napacha» False f c q) :
    p-q=c ∧ (p=q ↔ c=0) := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f c p : Nat) (q : test «rav-pappa» «rabbi-yochanan-b-napacha» True f c p) :
    p<f+c ∧ (p>f ↔ 2*p>f+c) := by
  simp [test,«rav-pappa»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FixedFineAdmissionChoice
