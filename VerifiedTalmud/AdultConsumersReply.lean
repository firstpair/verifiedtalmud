import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 46b:5-7. Rabbi Yohanan and Resh Lakish agree on liability of others who consume what a minor consecrated.
MODEL: For the argument’s possible readings require either the adult-liability premise or an independent rabbinic reading. Keep the objection about intervention when the minor eats outside these two answers.
-/
namespace Talmud.AdultConsumersReply
open Catalog

def test (v w : Person) (a l r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ (a ∧ l ∨ r)

theorem criterion (a r : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a True r ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a False r ↔ a ∧ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a l r : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a l r) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» (¬a) l r ↔ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.AdultConsumersReply
