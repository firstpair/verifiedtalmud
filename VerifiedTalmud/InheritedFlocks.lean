import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 39b:7-9. Rav Anan distinguishes like-for-like partition. Rav Naḥman rejects retroactive designation even there.
MODEL: Assume equal shares in each species and no fractional animals. Test only this route to restoring original shares.
-/
namespace Talmud.InheritedFlocks
open Catalog

def test (v : Person) (kids lambs : Nat) := v=«rav-anan» ∧ kids%2=0 ∧ lambs%2=0

theorem split (a b : Nat) :
    (test «rav-anan» a b ∧ ¬test «rav-nachman-b-yaakov» a b) ↔ (∃ x y, a=2*x ∧ b=2*y) := by
  constructor
  · intro h; unfold test at h; exact ⟨a/2,b/2,by omega,by omega⟩
  · rintro ⟨x,y,h,k⟩; simp [test,«rav-anan»,«rav-nachman-b-yaakov»]; omega

theorem total (a b : Nat) (h : (a+b)%2=0) :
    ¬test «rav-anan» a b ↔ a%2=1 ∧ b%2=1 := by
  simp [test] at * <;> omega

end Talmud.InheritedFlocks
