import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 129b:12. Rav quotes a zuz for a hundred of either of two services and nothing for a hundred moustache trims.
MODEL: Use complete hundred-service lots and additive prices only. No inference of individual prices.
-/
namespace Talmud.HundredLots
open Catalog

def test (v : Person) (a b _free : Nat) := if v=«rav» then a+b else 0

theorem conserve (a b c d x y : Nat) :
    test «rav» a b x=test «rav» c d y ↔ a+b=c+d := by
  simp [test] at * <;> omega

theorem replace (a b n x : Nat) :
    test «rav» (a-n) (b+n) x=test «rav» a b x ↔ n≤a := by
  simp [test] at * <;> omega

end Talmud.HundredLots
