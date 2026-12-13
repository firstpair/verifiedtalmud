import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 45b:16-20. Rav’s right and left distinction is reconciled with Rabbi Yehuda without the residual component proposed by Rav Adda bar Ahava.
MODEL: For reduced guarding, test residual ordinary halves under the competing readings. Assume only the right side was forewarned.
-/
namespace Talmud.DirectionalExposure
open Catalog

def test (v : Person) (right left : Nat) := left+(if v=«rav» then 0 else right)

theorem difference (r l : Nat) :
    r+l-test «rav» r l=r := by
  simp [test] at * <;> omega

theorem shift (r l n : Nat) :
    test «rav» (r-n) (l+n)=test «rav» r l+n := by
  simp [test] at * <;> omega

end Talmud.DirectionalExposure
