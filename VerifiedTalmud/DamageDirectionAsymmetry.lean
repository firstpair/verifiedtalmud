import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 38a:4-5. The baraita using Rabbi Yohanan’s Paran verse distinguishes opposite directions of ox damage.
MODEL: Compare the historical text’s assessed amounts without endorsement. Sum independent damages in the paying direction by prior status and hold reverse losses separate.
-/
namespace Talmud.DamageDirectionAsymmetry
open Catalog

def test (v : Person) (a b x n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (n=a+b ∧ n≤a+b+x)

theorem criterion (a b x n : Nat) (h : test «rabbi-yochanan-b-napacha» a b x n) :
    a+b+x-n=x := by
  simp [test] at * <;> grind

theorem boundary (a b x n : Nat) (h : test «rabbi-yochanan-b-napacha» a b x n) :
    test «rabbi-yochanan-b-napacha» b a x n ∧ (test «rabbi-yochanan-b-napacha» x 0 (a+b) n ↔ x=a+b) := by
  simp [test] at * <;> grind

end Talmud.DamageDirectionAsymmetry
