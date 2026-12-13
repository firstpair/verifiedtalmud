import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 48a:9-11. Rabbi Eliezer and Rabbi Akiva transfer different aspects of the comparison with the hair.
MODEL: For the nail case represent cutting as a strict decrease in length and growing as a strict increase. This abstracts the rival interpretations of doing without prescribing conduct.
-/
namespace Talmud.NailAnalogyDimension
open Catalog

def test (v : Person) (x y : Nat) := (v=«rabbi-eliezer-b-hyrcanus» ∧ y<x) ∨ (v=«rabbi-akiva» ∧ x<y)

theorem criterion (x y : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» x y ∨ test «rabbi-akiva» x y) ↔ x≠y := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (x y z : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x y) (q : test «rabbi-akiva» y z) :
    (z=x ↔ z-y=x-y) ∧ (test «rabbi-eliezer-b-hyrcanus» x z ↔ z-y<x-y) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.NailAnalogyDimension
