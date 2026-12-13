import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 6a:5-6. Rav Aha son of Rava adduces the debtor’s two replies but denial of the loan gives a competing explanation.
MODEL: Following prior admission, assume repayment on time accepted. Model the second reply as denial or as early repayment with disputed credibility. A denial counts as no repayment.
-/
namespace Talmud.PriorAdmissionReading
open Catalog

def test (v : Person) (d e p : Prop) := v=«rav-aha-b-rava» ∧ ((p ↔ ¬d ∧ e))

theorem criterion (d : Prop) :
    test «rav-aha-b-rava» d True False ∧ test «rav-aha-b-rava» d False False ↔ d := by
  simp [test] at * <;> grind

theorem boundary (d e : Prop) (h : test «rav-aha-b-rava» d e False) :
    test «rav-aha-b-rava» (¬d) e True ↔ e := by
  simp [test] at * <;> grind

end Talmud.PriorAdmissionReading
