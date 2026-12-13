import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:2:13. The Caesarean attribution connects the dedication dispute with buying ordinary lambs or already designated offerings.
MODEL: Test availability of a purchase without other obstacles.
-/
namespace Talmud.FestivalLambSellers
open Catalog

def test (v : Person) (o d : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (o ∨ d) ∨ v=«rabbi-shimon-b-lakish» ∧ d

theorem criterion (o d : Prop) :
    test «rabbi-yochanan-b-napacha» o d ∧ ¬test «rabbi-shimon-b-lakish» o d ↔ o ∧ ¬d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (o d : Prop) :
    (test «rabbi-yochanan-b-napacha» o d ↔ test «rabbi-shimon-b-lakish» o d) ∧ test «rabbi-yochanan-b-napacha» o d ↔ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FestivalLambSellers
