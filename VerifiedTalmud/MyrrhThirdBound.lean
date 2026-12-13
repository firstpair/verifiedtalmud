import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 9b:19. Rav Yirmeya bar Ammi identifies shemen hamor with oil from olives short of one third growth.
MODEL: Use integer growth units with a fixed mature size. Test only his identification, leaving the competing perfume interpretation separate.
-/
namespace Talmud.MyrrhThirdBound
open Catalog

def test (v : Person) (growth mature : Nat) := v=«rav-yirmeya-b-ammi» ∧ 3*growth<mature

theorem criterion (g m : Nat) :
    test «rav-yirmeya-b-ammi» g m ↔ g+1≤(m+2)/3 := by
  simp [test] at * <;> omega

theorem boundary (g m k : Nat) (_h : test «rav-yirmeya-b-ammi» g m) :
    ¬test «rav-yirmeya-b-ammi» (g+k) m ↔ m-3*g≤3*k := by
  simp [test] at * <;> grind

end Talmud.MyrrhThirdBound
