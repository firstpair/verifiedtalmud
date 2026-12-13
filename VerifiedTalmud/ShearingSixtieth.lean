import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 137b:5. Rav and Shmuel set first shearing at one in sixty.
MODEL: Compare exact shares for divisible lots only, assuming the underlying obligation. No inference about minimum flock or rounding.
-/
namespace Talmud.ShearingSixtieth
open Catalog

def test (v w : Person) (t g : Nat) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (t=60*g)

theorem criterion (t g x y : Nat) (h : test «rav» «shmuel-(amora)» t g) (q : test «rav» «shmuel-(amora)» x y) :
    test «rav» «shmuel-(amora)» (t+x) (g+y) ∧ test «rav» «shmuel-(amora)» (t-x) (g-y) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (t g x y : Nat) (h : test «rav» «shmuel-(amora)» t g) (q : test «rav» «shmuel-(amora)» x y) :
    (t<x ↔ g<y) ∧ (g<y → 60≤x-t) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ShearingSixtieth
