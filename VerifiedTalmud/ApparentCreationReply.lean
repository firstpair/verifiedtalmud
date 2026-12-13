import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:13:5. The objection to Rabbi Yannai’s report appeals to Rabbi Eleazar’s teaching on creation and proposes an already living calf.
MODEL: Test the offered alternatives for the appearance with a prohibition on explaining it by human creation. Flags c and p mark creation and a preexisting calf. Assume the two explanations exhaust the proposed reconstruction.
-/
namespace Talmud.ApparentCreationReply
open Catalog

def test (v w : Person) (c p a : Prop) := v=«rabbi-yannai» ∧ w=«rabbi-elazar-b-pedat» ∧ ((a ↔ c ∨ p) ∧ ¬c)

theorem criterion (c p : Prop) :
    test «rabbi-yannai» «rabbi-elazar-b-pedat» c p True ↔ ¬c ∧ p := by
  simp [test,«rabbi-yannai»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (c a : Prop) :
    test «rabbi-yannai» «rabbi-elazar-b-pedat» c False a ↔ ¬a ∧ ¬c := by
  simp [test,«rabbi-yannai»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.ApparentCreationReply
