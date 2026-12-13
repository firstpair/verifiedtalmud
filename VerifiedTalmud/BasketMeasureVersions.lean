import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 2:1:8. The reported measure is four qab for an ordinary basket and a seah for a large one.
MODEL: Use six qab per seah and whole baskets. Yonatan denotes the unqualified name only.
-/
namespace Talmud.BasketMeasureVersions
open Catalog

def test (v : Person) (s l q : Nat) := v=«rabbi-yonatan» ∧ (q=4*s+6*l)

theorem criterion (s l q : Nat) (h : test «rabbi-yonatan» s l q) :
    q-4*(s+l)=2*l ∧ q≤6*(s+l) := by
  simp [test] at * <;> grind

theorem boundary (s l q x y : Nat) (h : test «rabbi-yonatan» s l q) (k : test «rabbi-yonatan» x y q) (r : s+l=x+y) :
    s=x ∧ l=y := by
  simp [test] at * <;> grind

end Talmud.BasketMeasureVersions
