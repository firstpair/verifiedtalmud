import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 14a:14-15. Miriam’s prophecy is dated to when she was Aaron’s sister before Moses was born.
MODEL: Represent the three events by ordered dates with Aaron already born at prediction. Use birth as a provisional sign, not completion of the deliverance.
-/
namespace Talmud.MiriamPredictionInterval
open Catalog

def test (a b c : Person) (x y z : Nat) := a=«miriam» ∧ b=«aaron» ∧ c=«moses» ∧ x≤y ∧ y<z

theorem criterion (x y z : Nat) (q : test «miriam» «aaron» «moses» x y z) :
    (y-x)+(z-y)=z-x ∧ 1≤z-y := by
  simp [test,«miriam»,«aaron»,«moses»] at * <;> grind

theorem boundary (x y z : Nat) (q : test «miriam» «aaron» «moses» x y z) :
    (test «miriam» «aaron» «moses» x (y+1) z ↔ y-x+1<z-x) := by
  simp [test,«miriam»,«aaron»,«moses»] at * <;> grind

end Talmud.MiriamPredictionInterval
