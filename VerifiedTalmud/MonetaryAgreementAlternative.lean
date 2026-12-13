import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 29b:3. Rav Aha bar Yaakov keeps the monetary principle fixed but distinguishes the underlying positions.
MODEL: Represent liability as requiring both the shared value principle and the permissive valuation attributed here to Rabbi Shimon.
-/
namespace Talmud.MonetaryAgreementAlternative
open Catalog

def test (v w : Person) (m : Prop) := v=«rav-aha-b-yaakov» ∧ m ∧ w=«shimon-bar-yochai»

theorem criterion (m : Prop) :
    test «rav-aha-b-yaakov» «shimon-bar-yochai» m ∧ ¬test «rav-aha-b-yaakov» «rabbi-yehudah-b-ilai» m ↔ m := by
  simp [test,«rav-aha-b-yaakov»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m : Prop) (w : Person) (h : w=«rabbi-yehudah-b-ilai» ∨ w=«shimon-bar-yochai») :
    ¬test «rav-aha-b-yaakov» w m ∧ m ↔ w=«rabbi-yehudah-b-ilai» ∧ m := by
  simp [test,«rav-aha-b-yaakov»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.MonetaryAgreementAlternative
