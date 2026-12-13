import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 6a:2. Rabbi Yose explains all as a burnt offering by a shared restriction on consumption rather than shared classification.
MODEL: Let x be the number of purification offerings and y the burnt offerings among those under discussion. Track the count e eaten from either group under the comparison, with t the total. Assume both kinds occur.
-/
namespace Talmud.ReturnOfferingLanguage
open Catalog

def test (v : Person) (x y e t : Nat) := v=«rabbi-yose-b-chalafta» ∧ (0<x ∧ 0<y ∧ t=x+y ∧ e=0)

theorem criterion (x y e t : Nat) (q : test «rabbi-yose-b-chalafta» x y e t) :
    y<t ∧ t-e=t ∧ t-y=x := by
  simp [test] at * <;> grind

theorem boundary (x y e t : Nat) (q : test «rabbi-yose-b-chalafta» x y e t) :
    test «rabbi-yose-b-chalafta» y x e t ∧ ¬test «rabbi-yose-b-chalafta» 0 t e t := by
  simp [test] at * <;> grind

end Talmud.ReturnOfferingLanguage
