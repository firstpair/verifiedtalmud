import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 67a:12. In the alternative report from Rabbi Yonatan, the fifth attaches to one’s own robbery and not to the father’s.
MODEL: Use four principal units per additional unit. Compare mixed obligations where both principals remain due.
-/
namespace Talmud.InheritedSurcharge
open Catalog

def test (v : Person) (own inherited : Nat) := 4*(own+inherited)+(if v=«rabbi-yonatan» then own else own+inherited)

theorem discount (a b : Nat) :
    5*(a+b)-test «rabbi-yonatan» a b=b := by
  simp [test] at * <;> omega

theorem distinct (a b c d : Nat) (h : a+b=c+d) :
    test «rabbi-yonatan» a b=test «rabbi-yonatan» c d ↔ a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.InheritedSurcharge
