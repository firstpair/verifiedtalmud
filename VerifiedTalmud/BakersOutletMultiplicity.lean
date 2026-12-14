import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:4:4. Rabbi Jonah contrasts the distribution of ten bakers across nine retailers with the reversed problem.
MODEL: In the forward case assume each baker supplies exactly one retailer and none of the nine is empty. Count outlets with one, two or at least three suppliers, with extra suppliers recorded above three.
-/
namespace Talmud.BakersOutletMultiplicity
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbi-yonah» ∧ (a+b+c=9 ∧ a+2*b+3*c+d=10 ∧ (0<d → 0<c))

theorem criterion (a b c d : Nat) (h : test «rabbi-yonah» a b c d) :
    a=8 ∧ b=1 ∧ c=0 ∧ d=0 := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rabbi-yonah» a b c d) :
    9+9= a+2*b+3*c+d+8 ∧ ¬test «rabbi-yonah» 9 0 1 6 := by
  simp [test] at * <;> grind

end Talmud.BakersOutletMultiplicity
