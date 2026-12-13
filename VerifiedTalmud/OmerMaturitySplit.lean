import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:1:27. Rabbi Zeira’s report from Rabbi Elazar preserves post-fact validity where the colleagues disqualify.
MODEL: For the barley discussed distinguish having reached a third before the new year from the later class, and a proposed use from completed bringing. Apply the concluding temporal qualification in comparing the accounts.
-/
namespace Talmud.OmerMaturitySplit
open Catalog

def test (v w : Person) (e b : Prop) := v=«rav-zera» ∧ w=«rabbi-elazar-b-pedat» ∧ (¬e ∨ b)

theorem criterion (e b : Prop) :
    (test «rav-zera» «rabbi-elazar-b-pedat» e b ∧ e) ↔ e ∧ b := by
  simp [test,«rav-zera»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (e b : Prop) (q : test «rav-zera» «rabbi-elazar-b-pedat» e b) :
    (test «rav-zera» «rabbi-elazar-b-pedat» e (¬b) ↔ ¬e) ∧ (¬b → test «rav-zera» «rabbi-elazar-b-pedat» False True) := by
  simp [test,«rav-zera»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.OmerMaturitySplit
