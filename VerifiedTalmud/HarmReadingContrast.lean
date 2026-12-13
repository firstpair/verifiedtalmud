import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 35a:1. An alternative report places Rabbi Yohanan’s objection to Resh Lakish in the difference between actual harm and a judicial sentence.
MODEL: Take each reading as a proposed payment test under the verse alone. Require actual harm for the corresponding sentence, without making it sufficient or deciding the later teaching.
-/
namespace Talmud.HarmReadingContrast
open Catalog

def test (v w : Person) (q h s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ ((s → h) ∧ (q ∧ ¬h ∨ ¬q ∧ ¬s))

theorem criterion (h s : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False h s ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True h s ↔ h ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (h s : Prop) (a : s → h) :
    (test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True h s ↔ test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False h s) ↔ (h → s) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.HarmReadingContrast
