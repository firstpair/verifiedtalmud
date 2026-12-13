import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:3:5. The Jerusalem discussion compares ten classes, eight on one reading and nine under Rabban Gamliel and Rabbi Eliezer.
MODEL: Measure the number of classes merged relative to ten. Do not identify the two similarly named Eliezer ben Yaakov figures.
-/
namespace Talmud.ReturnedLineages
open Catalog

def test (v : Person) (base merged tally : Nat) := (v=«rabban-gamliel» ∨ v=«rabbi-eliezer-b-hyrcanus») ∧ tally+merged=base ∧ merged=1

theorem criterion (b t : Nat) (h : test «rabban-gamliel» b 1 t) (k : 2≤b) :
    b-t=t-(b-2) ∧ 2*t=b+(b-2) := by
  simp [test,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (m t : Nat) :
    test «rabbi-eliezer-b-hyrcanus» 10 m t ∧ t>8 ↔ m=1 ∧ t=9 := by
  simp [test,«rabban-gamliel»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.ReturnedLineages
