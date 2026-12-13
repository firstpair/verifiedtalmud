import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 140b:9-10. Rabbi Elazar restricts the dispute involving Rabbi Eliezer to the male pheasant.
MODEL: For the pheasant consider obligation under Rabbi Eliezer and the sages as reported, contrasting a rejected reading exempting both sexes under the sages. Hold the nesting circumstances fixed.
-/
namespace Talmud.PheasantSexDispute
open Catalog

def test (v w : Person) (m r b : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-elazar-b-pedat» ∧ (r ∨ ¬m ∧ ¬b)

theorem criterion (m r : Prop) :
    test «rabbi-eliezer-b-hyrcanus» «rabbi-elazar-b-pedat» m r False ∧ ¬test «rabbi-eliezer-b-hyrcanus» «rabbi-elazar-b-pedat» m r True ↔ ¬m ∧ ¬r := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (m b : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» «rabbi-elazar-b-pedat» m True b ∧ ¬test «rabbi-eliezer-b-hyrcanus» «rabbi-elazar-b-pedat» m False b) ↔ m ∨ b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.PheasantSexDispute
