import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 3:5:7. Rabbi Zeira cites Rabbi Eliezer’s seven-day loss against the thirty-day view for impurity on day 101.
MODEL: Compare days retained from a completed hundred. The offering question raised in reply remains logically independent of days invalidated.
-/
namespace Talmud.LateNazirInvalidation
open Catalog

def test (v : Person) (s : Prop) (n : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((s → n+7=100) ∧ (¬s → n+30=100))

theorem criterion (x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» True x) (q : test «rabbi-eliezer-b-hyrcanus» False y) :
    x=y+23 ∧ y<80 ∧ 80<x := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» True n ∨ test «rabbi-eliezer-b-hyrcanus» False n) ↔ n=70 ∨ n=93 := by
  simp [test] at * <;> grind

end Talmud.LateNazirInvalidation
