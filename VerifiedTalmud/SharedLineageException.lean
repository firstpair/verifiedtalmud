import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 70a:9. Resh Lakish asks whether the status reported requires Rabbi Akiva, but Rabbi Yohanan cites narrower agreement.
MODEL: Compare a general rule for prohibited unions with the additional premise that the particular two cases are conceded independently. Test only whether either route supports the cited classification.
-/
namespace Talmud.SharedLineageException
open Catalog

def test (v w : Person) (p c e : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yochanan-b-napacha» ∧ (p ∧ (c ∨ e))

theorem criterion (p e : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» p True e ∧ ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» p False e ↔ p ∧ ¬e := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p c e : Prop) (h : test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» p c e) (q : e) :
    test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» p (¬c) e ∧ test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» p c True := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SharedLineageException
