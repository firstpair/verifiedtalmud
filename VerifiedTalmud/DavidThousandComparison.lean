import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 10a:23. Rabbi Yehoshua ben Levi’s reading prefers a day of David’s Torah study to Solomon’s thousand offerings.
MODEL: Do not impose a price on either. Model the preference as a strict relation on tagged bundles and assume transitivity only for the conditional inference.
-/
namespace Talmud.DavidThousandComparison
open Catalog

def test (a b : Person) (pref : Person → Nat → Person → Nat → Prop) := pref a 1 b 1000

theorem criterion (pref : Person → Nat → Person → Nat → Prop) (h : test «king-david» «king-solomon» pref) (asym : ∀ a n b m, pref a n b m → ¬pref b m a n) :
    ¬pref «king-solomon» 1000 «king-david» 1 := by
  exact asym _ _ _ _ h

theorem boundary (pref : Person → Nat → Person → Nat → Prop) (h : test «king-david» «king-solomon» pref) (tr : ∀ a n b m c k, pref a n b m → pref b m c k → pref a n c k) (x : Nat) (p : pref «king-solomon» 1000 «king-solomon» x) :
    pref «king-david» 1 «king-solomon» x := by
  exact tr _ _ _ _ _ _ h p

end Talmud.DavidThousandComparison
