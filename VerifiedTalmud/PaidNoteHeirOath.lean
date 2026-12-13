import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 8:6:11. Rabbi Eleazar distinguishes the heir’s own oath from the compromised-note oath imposed on the father.
MODEL: Track a paternal instruction, oral notice and a discovered record of payment as separate bars to truthfully making the heir’s declaration, without inferring payment from mere uncertainty.
-/
namespace Talmud.PaidNoteHeirOath
open Catalog

def test (v : Person) (i o r : Prop) := v=«rabbi-elazar-b-pedat» ∧ (¬i ∧ ¬o ∧ ¬r)

theorem criterion (i o r : Prop) :
    ¬test «rabbi-elazar-b-pedat» i o r ∧ test «rabbi-elazar-b-pedat» i o False ↔ ¬i ∧ ¬o ∧ r := by
  simp [test] at * <;> grind

theorem boundary (i o r : Prop) (h : ¬test «rabbi-elazar-b-pedat» i o r) :
    test «rabbi-elazar-b-pedat» False o r ↔ i ∧ ¬o ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.PaidNoteHeirOath
