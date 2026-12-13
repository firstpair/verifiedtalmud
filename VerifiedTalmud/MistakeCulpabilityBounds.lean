import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 7b:4. Rava and Abaye assign opposite degrees of culpability to a mistaken belief in permission.
MODEL: Use an ordinal illustration of the classifications. Place ordinary inadvertence strictly between circumstances beyond control and conduct close to intention. No new sanction is inferred.
-/
namespace Talmud.MistakeCulpabilityBounds
open Catalog

def test (v : Person) (l m h t : Nat) := l<m ∧ m<h ∧ (v=«rava» ∧ t=h ∨ v=«abaye» ∧ t=l)

theorem criterion (l m h x y : Nat) (q : test «rava» l m h x) (r : test «abaye» l m h y) :
    y<m ∧ m<x ∧ y+2≤x := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (l m h x y : Nat) (q : test «rava» l m h x) (r : test «abaye» l m h y) (s : x=y+2) :
    m=y+1 ∧ x=m+1 := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.MistakeCulpabilityBounds
