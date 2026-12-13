import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:4:12. Rabbi Yishmael’s praise of Ben Dama prompts an objection about when the verse applies.
MODEL: Model the proposed protective reading with separate present and future bite propositions. Compare a future-only conclusion with a timeless one. No inference about treatment follows.
-/
namespace Talmud.FenceVerseTwoHorizons
open Catalog

def test (v w : Person) (b p f : Prop) := v=«rabbi-yishmael-b-elisha» ∧ w=«rabbi-elazar-b-dima» ∧ (¬f ∧ (b → ¬p))

theorem criterion (p f : Prop) :
    test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-dima» False p f ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-dima» True p f ↔ p ∧ ¬f := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-elazar-b-dima»] at * <;> grind

theorem boundary (b p f : Prop) (q : test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-dima» b p f) (r : p) :
    ¬b ∧ ¬test «rabbi-yishmael-b-elisha» «rabbi-elazar-b-dima» False f p := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-elazar-b-dima»] at * <;> grind

end Talmud.FenceVerseTwoHorizons
