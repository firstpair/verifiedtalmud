import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 138a:14-18. Rav Hisda invokes retained trees and Rava questions the analogy because commencement binds a field differently.
MODEL: Compare the seller-retention criterion for fleece with the qualified tree precedent. Treat beginning harvest as necessary for the specific whole-field obligation. Do not decide the final attribution.
-/
namespace Talmud.SellerRemainderAnalogy
open Catalog

def test (v w : Person) (r b : Prop) := v=«rav-chisda» ∧ w=«rava» ∧ (r ∧ b)

theorem criterion (r b : Prop) :
    (r ∧ ¬test «rav-chisda» «rava» r b) ↔ r ∧ ¬b := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

theorem boundary (r b : Prop) (q : ¬test «rav-chisda» «rava» r b) :
    (test «rav-chisda» «rava» True b ∧ ¬test «rav-chisda» «rava» r True ↔ b) ∧ (test «rav-chisda» «rava» r True → ¬b) := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.SellerRemainderAnalogy
