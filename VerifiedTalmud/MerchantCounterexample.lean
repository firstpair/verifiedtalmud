import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 46b:7-9. Rava opposes the proposed interpretation of Rabbi Shimon with the clothing merchants.
MODEL: Restrict to unintentional activity. Test the proposed implication from Torah-level intentional prohibition to prohibition even absent intent.
-/
namespace Talmud.MerchantCounterexample
open Catalog

def test (v : Person) (authority : Person) (torah allowed : Prop) := v=«rava» ∧ authority=«shimon-bar-yochai» ∧ torah ∧ allowed

theorem counter (t a : Prop) :
    test «rava» «shimon-bar-yochai» t a ↔ ¬(t → ¬a) := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

theorem essential (t a : Prop) (h : test «rava» «shimon-bar-yochai» t a) :
    ¬test «rava» «shimon-bar-yochai» (¬t) a ∧ ¬test «rava» «shimon-bar-yochai» t (¬a) := by
  simp [test,«rava»,«shimon-bar-yochai»] at * <;> grind

end Talmud.MerchantCounterexample
