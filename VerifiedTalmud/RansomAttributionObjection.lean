import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 43b:15-17. Abaye compares Rabbi Yohanan’s inclusion with Resh Lakish’s exemption and the answer questions crossing authorities.
MODEL: Assume the proposed parallel p would give Rabbi Yohanan the analogous fine f. Resh Lakish denies the fine. Let u additionally demand unanimity. Neither the analogy nor unanimity is presupposed.
-/
namespace Talmud.RansomAttributionObjection
open Catalog

def test (v w : Person) (p f u : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ ((p → f) ∧ (u → ¬f))

theorem criterion (p f u : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p f u) :
    ¬(p ∧ u) ∧ (p → test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p f False) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p u : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p True u ∧ test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» p False u ↔ ¬p ∧ ¬u := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RansomAttributionObjection
