import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 60b:1-4. Rabbi Yishmael contrasts firstborn and first fruits, then invokes textual juxtaposition for the tithe.
MODEL: Represent the two special features as objections to the individual analogies. Test reliance on the verse at this stage, before a common-factor argument.
-/
namespace Talmud.TitheProofRoutes
open Catalog

def test (v : Person) (blood placement verse : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (¬blood ∨ ¬placement ∨ verse)

theorem criterion (b p v : Prop) :
    test «rabbi-yishmael-b-elisha» b p v ∧ ¬test «rabbi-yishmael-b-elisha» b p False ↔ b ∧ p ∧ v := by
  simp [test] at * <;> grind

theorem boundary (b p : Prop) :
    (¬test «rabbi-yishmael-b-elisha» b p False ∧ test «rabbi-yishmael-b-elisha» b False False ∧ test «rabbi-yishmael-b-elisha» False p False) ↔ b ∧ p := by
  simp [test] at * <;> grind

end Talmud.TitheProofRoutes
