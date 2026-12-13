import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:5:10. Rav’s flax blight challenges the general report in the name of Resh Lakish.
MODEL: Compare unrestricted protection with the proposed exception for those whose merit benefits others. Membership is hypothetical. No attribution of the anonymous replies.
-/
namespace Talmud.FlaxMeritException
open Catalog

def test (v w : Person) (r m b : Prop) := v=«rav» ∧ w=«rabbi-shimon-b-lakish» ∧ (b → r ∧ m)

theorem criterion (m b : Prop) :
    test «rav» «rabbi-shimon-b-lakish» True m b ∧ ¬test «rav» «rabbi-shimon-b-lakish» False m b ↔ m ∧ b := by
  simp [test,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r m : Prop) :
    test «rav» «rabbi-shimon-b-lakish» r m True ∧ test «rav» «rabbi-shimon-b-lakish» r m False ↔ r ∧ m := by
  simp [test,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FlaxMeritException
