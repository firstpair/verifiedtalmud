import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 29a:17-19. Resh Lakish’s custody interpretation faces Rabbi Yohanan’s comparison with express delivery instructions.
MODEL: Distinguish unauthorized transfer of custody from validity of a delivery conditioned on compliance. Test the readings assuming the instruction is binding on the second reading only.
-/
namespace Talmud.AgencyOrderAnalogy
open Catalog

def test (v : Person) (d c : Prop) := (v=«rabbi-shimon-b-lakish» ∧ d) ∨ (v=«rabbi-yochanan-b-napacha» ∧ d ∧ c)

theorem criterion (d c : Prop) :
    test «rabbi-shimon-b-lakish» d c ∧ ¬test «rabbi-yochanan-b-napacha» d c ↔ d ∧ ¬c := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d c : Prop) :
    (test «rabbi-shimon-b-lakish» d c ↔ test «rabbi-yochanan-b-napacha» d c) ∧ (test «rabbi-shimon-b-lakish» d (¬c) ↔ test «rabbi-yochanan-b-napacha» d (¬c)) ↔ ¬d := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AgencyOrderAnalogy
