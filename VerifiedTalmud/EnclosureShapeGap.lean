import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 23a:7. Rabbi Eliezer and Rabbi Yose differ about excess length in a small enclosure.
MODEL: Compare the literal formulations in whole cubits, holding the area limit satisfied. Treat twice the width as an inclusive upper comparison, without deciding later reinterpretations.
-/
namespace Talmud.EnclosureShapeGap
open Catalog

def test (v : Person) (x y : Nat) := 0<y ∧ y≤x ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ x=y ∨ v=«rabbi-yose-b-chalafta» ∧ x≤2*y)

theorem criterion (x y : Nat) :
    test «rabbi-yose-b-chalafta» x y ∧ ¬test «rabbi-eliezer-b-hyrcanus» x y ↔ y<x ∧ x≤2*y := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (x y : Nat) (h : test «rabbi-yose-b-chalafta» x y) :
    (test «rabbi-eliezer-b-hyrcanus» x (y+(x-y)) ∧ (¬test «rabbi-yose-b-chalafta» (x+1) y ↔ x=2*y)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.EnclosureShapeGap
