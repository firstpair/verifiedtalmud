import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 49a:9. Rabbi Akiva is read here with Rabbi Shimon ben Menasya on damage between ordinary and consecrated property.
MODEL: For mixed ownership only use full loss when the consecrated ox is harmed and zero in reverse, independently of prior status. No independent conclusion about grade of land.
-/
namespace Talmud.ConsecratedOxDirection
open Catalog

def test (v w : Person) (h : Prop) (d x : Nat) := v=«rabbi-akiva» ∧ w=«rabbi-shimon-b-menasya» ∧ ((h ∧ x=d ∨ ¬h ∧ x=0))

theorem criterion (h : Prop) (d x y : Nat) (q : test «rabbi-akiva» «rabbi-shimon-b-menasya» h d x) (k : test «rabbi-akiva» «rabbi-shimon-b-menasya» (¬h) d y) :
    x+y=d ∧ (x=0 ∨ y=0) := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-menasya»] at * <;> grind

theorem boundary (d x : Nat) :
    test «rabbi-akiva» «rabbi-shimon-b-menasya» True d x ∧ test «rabbi-akiva» «rabbi-shimon-b-menasya» False d x ↔ d=0 ∧ x=0 := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-menasya»] at * <;> grind

end Talmud.ConsecratedOxDirection
