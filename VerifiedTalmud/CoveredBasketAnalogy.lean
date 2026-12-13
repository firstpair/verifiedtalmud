import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 4a:1-4. The two replies concerning Shammai and Hillel distinguish inspection from covering.
MODEL: Model whether a basket falls on the proposed disputed side of each distinction. Common occurrence defeats either safeguard in the comparison. For a covered basket assume access during use.
-/
namespace Talmud.CoveredBasketAnalogy
open Catalog

def test (v w : Person) (e i c f : Prop) := v=«shammai» ∧ w=«hillel» ∧ (¬f ∧ (e ∧ i ∨ ¬e ∧ c))

theorem criterion (i c f : Prop) :
    (test «shammai» «hillel» True i c f ↔ test «shammai» «hillel» False i c f) ↔ f ∨ (i ↔ c) := by
  simp [test,«shammai»,«hillel»] at * <;> grind

theorem boundary (i c : Prop) :
    test «shammai» «hillel» True i c False ∧ ¬test «shammai» «hillel» False i c False ↔ i ∧ ¬c := by
  simp [test,«shammai»,«hillel»] at * <;> grind

end Talmud.CoveredBasketAnalogy
