import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46b:2-5. Rabbi Yohanan limits the immediate seventh-day permission to children and Resh Lakish treats their mention as ordinary practice.
MODEL: Restrict to an etrog after performance, on the seventh or eighth day. Let c mark children and e the eighth day. Compare reported release from designation, excluding the sukkah itself.
-/
namespace Talmud.EtrogAdultInference
open Catalog

def test (v : Person) (c e : Prop) := (v=«rabbi-yochanan-b-napacha» ∧ (c ∨ e)) ∨ v=«rabbi-shimon-b-lakish»

theorem criterion (c e : Prop) :
    test «rabbi-shimon-b-lakish» c e ∧ ¬test «rabbi-yochanan-b-napacha» c e ↔ ¬c ∧ ¬e := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (c : Prop) :
    (test «rabbi-yochanan-b-napacha» c False ↔ test «rabbi-shimon-b-lakish» c False) ∧ test «rabbi-yochanan-b-napacha» c True ↔ c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.EtrogAdultInference
