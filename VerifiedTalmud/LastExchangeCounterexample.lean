import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 9b:10-12. Ulla’s explanation of Rabbi Shimon faces an objection about the last item received in a seventh-year exchange.
MODEL: Test a proposed counterexample with original restricted o and permitted replacement. Use f to mark the final exchange item and r independent restriction. The reply treats the final item as restricted.
-/
namespace Talmud.LastExchangeCounterexample
open Catalog

def test (v w : Person) (o f r : Prop) := v=«ulla» ∧ w=«shimon-bar-yochai» ∧ (o ∧ ¬(f ∨ r))

theorem criterion (o f r : Prop) :
    test «ulla» «shimon-bar-yochai» o f r ∧ ¬test «ulla» «shimon-bar-yochai» o True r ↔ o ∧ ¬f ∧ ¬r := by
  simp [test,«ulla»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (o f r : Prop) (h : o) :
    (¬test «ulla» «shimon-bar-yochai» o f r ↔ f ∨ r) ∧ ¬test «ulla» «shimon-bar-yochai» o True False := by
  simp [test,«ulla»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LastExchangeCounterexample
