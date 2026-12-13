import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:5:4. Rabbi Elazar takes Rabbi Meir’s public offering exemption to include even a calf.
MODEL: Follow the Hebrew שאין דרכו להתחלף against the positive English gloss. Model an exempt meritorious case without ordinary confusion. Do not decide the later dispute.
-/
namespace Talmud.CalfExemptionReading
open Catalog

def test (v w : Person) (m c e : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-meir» ∧ (m ∧ ¬c ∧ e)

theorem criterion (m c e : Prop) (h : test «rabbi-elazar-b-pedat» «rabbi-meir» m c e) :
    ¬(e → c) ∧ ¬(e ↔ m ∧ c) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-meir»] at * <;> grind

theorem boundary (m c e : Prop) (h : test «rabbi-elazar-b-pedat» «rabbi-meir» m c e) (p : Prop) :
    (e → c ∨ p) ↔ p := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-meir»] at * <;> grind

end Talmud.CalfExemptionReading
