import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:1:8. The silver-basket question is used to distinguish Rabbi Jonah’s correction from Rabbi Jeremiah’s.
MODEL: Follow the bracketed identification of Jonah. Each gets a different correction. Treat the question as evidence for the vessel correction only when its relevance is accepted.
-/
namespace Talmud.SilverBasketAttribution
open Catalog

def test (v w : Person) (q x y : Prop) := v=«rabbi-yonah» ∧ w=«rabbi-yirmeyah» ∧ ((x ↔ ¬y) ∧ (q → x))

theorem criterion (x y : Prop) :
    test «rabbi-yonah» «rabbi-yirmeyah» True x y ↔ x ∧ ¬y := by
  simp [test,«rabbi-yonah»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (q x y : Prop) (h : test «rabbi-yonah» «rabbi-yirmeyah» q x y) :
    test «rabbi-yonah» «rabbi-yirmeyah» q y x ↔ ¬q := by
  simp [test,«rabbi-yonah»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.SilverBasketAttribution
