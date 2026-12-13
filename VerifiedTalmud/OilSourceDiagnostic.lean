import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 107a:13-17. Rav Pappa challenges the proposed shared meal-offering source for Rabbi’s three-log rule.
MODEL: Compare the proposals, with p marking Rav Pappa’s account, m the meal source and x the inferred minimum in log. His model imports the source measure. The alternative imports eligibility alone.
-/
namespace Talmud.OilSourceDiagnostic
open Catalog

def test (v w : Person) (p m : Prop) (x : Nat) := v=«rav-pappa» ∧ w=«rabi» ∧ ((p → ((m ∧ x=1) ∨ (¬m ∧ x=3))) ∧ (¬p → m ∧ x=3))

theorem criterion (p m : Prop) (h : test «rav-pappa» «rabi» p m 3) :
    ¬(p ↔ m) := by
  simp [test,«rav-pappa»,«rabi»] at * <;> grind

theorem boundary (x y q : Nat) (h : test «rav-pappa» «rabi» True True x) (k : test «rav-pappa» «rabi» False True y) :
    x≤q ∧ q<y ↔ q=1 ∨ q=2 := by
  simp [test,«rav-pappa»,«rabi»] at * <;> grind

end Talmud.OilSourceDiagnostic
