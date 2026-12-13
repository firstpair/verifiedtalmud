import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 35a:5-6. Rava’s objection to Rav Huna invokes extension of an oath, and trust is offered as a resolution.
MODEL: Track the basic duty absent trust, trust in loss, and availability of extension for value, independently of confidence in valuation.
-/
namespace Talmud.CollateralExtendedOath
open Catalog

def test (v w : Person) (b t e : Prop) := v=«rava» ∧ w=«rav-huna» ∧ (b ∧ ¬t ∧ e)

theorem criterion (b t : Prop) :
    test «rava» «rav-huna» b t True ∧ ¬test «rava» «rav-huna» b t False ↔ b ∧ ¬t := by
  simp [test,«rava»,«rav-huna»] at * <;> grind

theorem boundary (b t e : Prop) (q : b) (h : e) :
    ¬test «rava» «rav-huna» b t e ↔ t := by
  simp [test,«rava»,«rav-huna»] at * <;> grind

end Talmud.CollateralExtendedOath
