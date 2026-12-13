import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 124b:4. Rava distinguishes prospective prohibition from retrospective effect of a decision following Rabbi.
MODEL: Restrict to this disputed ruling. Let d mark issuance, p prior permission to issue it, and e effectiveness of the issued decision. No effectiveness without an issued decision.
-/
namespace Talmud.JudicialPreferenceValidity
open Catalog

def test (v w : Person) (d p e : Prop) := v=«rava» ∧ w=«rabi» ∧ (¬p ∧ (d ↔ e))

theorem criterion (d p e : Prop) (h : test «rava» «rabi» d p e) :
    ((e → p) ↔ ¬d) ∧ (¬p ∧ e ↔ d) := by
  simp [test,«rava»,«rabi»] at * <;> grind

theorem boundary (p e : Prop) :
    (test «rava» «rabi» True p e ∨ test «rava» «rabi» False p e) ↔ ¬p ∧ ¬(test «rava» «rabi» True p e ∧ test «rava» «rabi» False p e) := by
  simp [test,«rava»,«rabi»] at * <;> grind

end Talmud.JudicialPreferenceValidity
