import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 75b:9. Rabbi Yose son of Rabbi Hanina reconciles the two dew verses by placing dew on both sides of the manna.
MODEL: Use ordered vertical positions l for lower dew, m for manna and u for upper dew. Separate positions in a discrete model without attributing thickness to the text.
-/
namespace Talmud.MannaLayerSeparation
open Catalog

def test (v : Person) (l m u : Nat) := v=«rabbi-yose-b-chanina» ∧ (l<m ∧ m<u)

theorem criterion (l m u : Nat) (q : test «rabbi-yose-b-chanina» l m u) :
    l+2≤u ∧ u-l=(m-l)+(u-m) := by
  simp [test] at * <;> grind

theorem boundary (l m u : Nat) (q : test «rabbi-yose-b-chanina» l m u) (h : u=l+2) :
    m=l+1 ∧ u=m+1 := by
  simp [test] at * <;> grind

end Talmud.MannaLayerSeparation
