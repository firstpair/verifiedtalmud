import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 114b:10. The tanna’im retained Ze’eiri’s addition but did not fix Rav Sheshet’s further example in their version.
MODEL: Each proposal contributes a single distinct case. Distinguish proposed from retained additions.
-/
namespace Talmud.FixedAdditions
open Catalog

def test (v : Person) (before after : Nat) := after=before+(if v=«zeiri» then 1 else 0)

theorem difference (b x y : Nat) (h : test «rav-sheshet» b x) (k : test «zeiri» b y) :
    y=x+1 ∧ b=x := by
  simp [test,«rav-sheshet»,«zeiri»] at * <;> omega

theorem chain (b x y : Nat) (h : test «zeiri» b x) (k : test «rav-sheshet» x y) :
    test «zeiri» b y ∧ ¬test «rav-sheshet» b y := by
  simp [test,«rav-sheshet»,«zeiri»] at * <;> omega

end Talmud.FixedAdditions
