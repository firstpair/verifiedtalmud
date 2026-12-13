import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 2a:12-15. Rabbi Yehuda reasons from exclusion at laying hands to exclusion at substitution. The Sages infer inclusion in reverse.
MODEL: Encode the negative and positive arguments separately rather than assuming a biconditional.
-/
namespace Talmud.HeirAnalogy
open Catalog

def test (v : Person) (lay substitute : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬lay ∧ (¬lay → ¬substitute)

theorem closure (l s : Prop) :
    test «rabbi-yehudah-b-ilai» l s ↔ ¬l ∧ ¬s := by
  simp [test] at * <;> grind

theorem agreement (l s : Prop) (h : test «rabbi-yehudah-b-ilai» l s) :
    (s → l) ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.HeirAnalogy
