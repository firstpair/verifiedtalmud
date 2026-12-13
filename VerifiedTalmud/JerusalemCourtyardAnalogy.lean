import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 3:3:4. Resh Lakish and Rabbi Yonah distinguish inducing tevel from retaining a status by analogy to a protected court.
MODEL: Represent two proposed consequences of the comparison as independent implications. Do not infer either speaker denies the other consequence.
-/
namespace Talmud.JerusalemCourtyardAnalogy
open Catalog

def test (v : Person) (c t r : Prop) := v=«rabbi-shimon-b-lakish» ∧ (c → t) ∨ v=«rabbi-yonah» ∧ (c → r)

theorem criterion (c t r : Prop) :
    (test «rabbi-shimon-b-lakish» c t r ↔ test «rabbi-yonah» c t r) ↔ (c → (t ↔ r)) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yonah»] at * <;> grind

theorem boundary (c t r : Prop) (h : test «rabbi-yonah» c t r) (k : ¬test «rabbi-shimon-b-lakish» c t r) :
    r ∧ ¬t ∧ ¬(r → t) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yonah»] at * <;> grind

end Talmud.JerusalemCourtyardAnalogy
