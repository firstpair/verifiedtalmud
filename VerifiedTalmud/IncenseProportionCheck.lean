import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:5:5. Rabbi insists on proportion and the passage explains a half batch as half of every ingredient.
MODEL: Test any two components in exact common units. Do not infer a decision about thirds or quarters from the accepted half case.
-/
namespace Talmud.IncenseProportionCheck
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabi» ∧ 2*x=a ∧ 2*y=b

theorem criterion (a b x y : Nat) (h : 2*(x+y)=a+b) :
    test «rabi» a b x y ↔ 2*x=a := by
  simp [test] at * <;> grind

theorem boundary (a b x y k : Nat) (h : test «rabi» a b x y) (q : 0<k) (r : k≤y) :
    2*((x+k)+(y-k))=a+b ∧ ¬test «rabi» a b (x+k) (y-k) := by
  simp [test] at * <;> grind

end Talmud.IncenseProportionCheck
