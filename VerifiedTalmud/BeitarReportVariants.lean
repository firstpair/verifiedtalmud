import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 57b:9. The exposition attributes a double sixty to Hadrian and either four hundred or four thousand to Vespasian, in units of ten thousand.
MODEL: Compare the literary numbers only, reading the first as additive from the explicit doubling. No historical attribution is endorsed.
-/
namespace Talmud.BeitarReportVariants
open Catalog

def test (v : Person) (count : Nat) := v=«hadrian» ∧ count=60+60 ∨ v=«aspasyanos» ∧ (count=400 ∨ count=4000)

theorem criterion (a b : Nat) (_h : test «hadrian» a) (_k : test «aspasyanos» b) :
    3*a<b ∧ b<34*a := by
  simp [test,«hadrian»,«aspasyanos»] at * <;> grind

theorem boundary (b c : Nat) (_h : test «aspasyanos» b) (_k : test «aspasyanos» c) (_l : b<c) :
    c=10*b ∧ c-b=3600 := by
  simp [test,«hadrian»,«aspasyanos»] at * <;> grind

end Talmud.BeitarReportVariants
