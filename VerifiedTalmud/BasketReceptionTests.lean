import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 8:1:5. Ulla bar Yishmael discounts a claim to her basket even if gold. Yoḥanan requires use and Resh Lakish attachment.
MODEL: Isolate this basket objection alone. Treat use and attachment as independent and leave Yose’s refinements aside.
-/
namespace Talmud.BasketReceptionTests
open Catalog

def test (v : Person) (use tied : Prop) := v=«ulla-bar-yishmael» ∨ v=«rabbi-yochanan-b-napacha» ∧ use ∨ v=«rabbi-shimon-b-lakish» ∧ tied

theorem criterion (u t : Prop) :
    test «ulla-bar-yishmael» u t ∧ ¬test «rabbi-yochanan-b-napacha» u t ∧ ¬test «rabbi-shimon-b-lakish» u t ↔ ¬u ∧ ¬t := by
  simp [test,«ulla-bar-yishmael»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (u t : Prop) :
    ((test «rabbi-yochanan-b-napacha» u t ↔ test «rabbi-shimon-b-lakish» u t) ∧ (test «rabbi-yochanan-b-napacha» u t ∨ test «rabbi-shimon-b-lakish» u t)) ↔ u ∧ t := by
  simp [test,«ulla-bar-yishmael»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BasketReceptionTests
