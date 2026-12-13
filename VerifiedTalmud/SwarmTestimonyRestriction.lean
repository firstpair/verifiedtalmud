import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:10:8. Rabbi Yohanan confines the minor’s exception to the swarm. Rabbi Zeira proposes an immediate report.
MODEL: Restrict to the otherwise eligible flying swarm and test combined restrictions apart from retrospective adult testimony.
-/
namespace Talmud.SwarmTestimonyRestriction
open Catalog

def test (v : Person) (s i : Prop) := v=«rabbi-yochanan-b-napacha» ∧ s ∨ v=«rav-zera» ∧ s ∧ i

theorem criterion (s i : Prop) :
    test «rabbi-yochanan-b-napacha» s i ∧ ¬test «rav-zera» s i ↔ s ∧ ¬i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

theorem boundary (s i : Prop) :
    test «rav-zera» s i ∨ test «rav-zera» s (¬i) ↔ test «rabbi-yochanan-b-napacha» s i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-zera»] at * <;> grind

end Talmud.SwarmTestimonyRestriction
