import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:16. The discussion contrasts Rabbi and Rabbi Eleazar son of Rabbi Shimon, resolving the difficulty by a special leniency for light cases.
MODEL: For the products themselves test a general obligation subject to relief only for both doubt d and lightness e. Compare the proposed blanket exemption with the qualified rule. t records tithe obligation.
-/
namespace Talmud.LightDemaiException
open Catalog

def test (v : Person) (d e t : Prop) := (v=«rabi» ∧ (t ↔ ¬(d ∧ e))) ∨ (v=«rabbi-elazar-b-shimon» ∧ ¬t)

theorem criterion (d e t : Prop) :
    test «rabi» d e t ∧ test «rabbi-elazar-b-shimon» d e t ↔ d ∧ e ∧ ¬t := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (d e : Prop) :
    test «rabi» d e False ∧ test «rabi» False e True ↔ d ∧ e := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.LightDemaiException
