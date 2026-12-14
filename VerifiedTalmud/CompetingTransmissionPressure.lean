import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 60a:5-6. The version transmitted by Rav Huna faces an objection from Rav Amram’s contrary report about the underlying rule.
MODEL: Test the additional assumption that the accepted ruling requires acceptance of its proposed reason. Keep that dependency defeasible since the difficulty remains open.
-/
namespace Talmud.CompetingTransmissionPressure
open Catalog

def test (v w : Person) (a r e : Prop) := v=«rav-huna» ∧ w=«rav-amram» ∧ ((a ∧ r → e) ∧ ¬e)

theorem criterion (a r e : Prop) (h : test «rav-huna» «rav-amram» a r e) (q : a) :
    ¬r ∧ ¬test «rav-huna» «rav-amram» a True e := by
  simp [test,«rav-huna»,«rav-amram»] at * <;> grind

theorem boundary (a r : Prop) :
    ¬test «rav-huna» «rav-amram» a r False ∧ ¬test «rav-huna» «rav-amram» a r True ↔ a ∧ r := by
  simp [test,«rav-huna»,«rav-amram»] at * <;> grind

end Talmud.CompetingTransmissionPressure
