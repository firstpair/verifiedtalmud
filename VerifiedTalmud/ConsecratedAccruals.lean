import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 79a:5-10. Rabbi Yose includes later growth from consecrated property. Rabbi Yehuda distinguishes all subsequent additions.
MODEL: Count disjoint preexisting, grown and externally arriving units. Test contents only.
-/
namespace Talmud.ConsecratedAccruals
open Catalog

def test (v : Person) (initial grown _incoming : Nat) := initial+(if v=«rabbi-yose-b-chalafta» then grown else 0)

theorem gap (a b c : Nat) :
    test «rabbi-yose-b-chalafta» a b c-test «rabbi-yehudah-b-ilai» a b c=b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem recover (a b c x y z : Nat) (h : a+b+c=x+y+z) (k : test «rabbi-yehudah-b-ilai» a b c=test «rabbi-yehudah-b-ilai» x y z) :
    test «rabbi-yose-b-chalafta» a b c=test «rabbi-yose-b-chalafta» x y z ↔ b=y ∧ c=z := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.ConsecratedAccruals
