import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 29b:15-16. Rabbi lists exceptions to the altar restriction and describes the reversed direction as an allusion.
MODEL: Test only necessary conditions in this discussion. Require a qualifying transgression while excluding the listed spousal and reverse payments. Passing is not a sufficient legal decision.
-/
namespace Talmud.PaymentExclusionCheck
open Catalog

def test (v : Person) (e s r p : Prop) := v=«rabi» ∧ ((p → e) ∧ (s → ¬p) ∧ (r → ¬p))

theorem criterion (e s r : Prop) :
    test «rabi» e s r False ∧ ¬test «rabi» e s r True ↔ ¬e ∨ s ∨ r := by
  simp [test] at * <;> grind

theorem boundary (e s r : Prop) (q : e) :
    test «rabi» e False r True ∧ ¬test «rabi» e s False True ↔ ¬r ∧ s := by
  simp [test] at * <;> grind

end Talmud.PaymentExclusionCheck
