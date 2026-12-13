import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:6:3. Rabbi Yohanan’s question is distinguished from the two cases already disposed of in the reply.
MODEL: The difficulty requires escaping both the convert and the ordinary Israelite branches. For descendants test the suggested analogy with the daughter of a male hallel as defeating ordinary classification alone, without deciding marriage eligibility.
-/
namespace Talmud.ConvertsDaughterQuestion
open Catalog

def test (v : Person) (c i a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬c ∧ ¬(i ∧ ¬a))

theorem criterion (c i : Prop) :
    test «rabbi-yochanan-b-napacha» c i True ∧ ¬test «rabbi-yochanan-b-napacha» c i False ↔ ¬c ∧ i := by
  simp [test] at * <;> grind

theorem boundary (c i a : Prop) (h : test «rabbi-yochanan-b-napacha» c i a) :
    test «rabbi-yochanan-b-napacha» c i (¬a) ↔ ¬i := by
  simp [test] at * <;> grind

end Talmud.ConvertsDaughterQuestion
