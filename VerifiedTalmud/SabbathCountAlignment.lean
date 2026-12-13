import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:1:2. Rabbi Abba distinguishes an oath list wholly about liability from paired Sabbath cases.
MODEL: Model a matched exempt example for each of the four liable cases, without counting other unmatched exemptions. Compare the rival split of four total and the proposed twelve exemptions.
-/
namespace Talmud.SabbathCountAlignment
open Catalog

def test (v : Person) (l e n : Nat) := v=«rabbi-abba» ∧ (l=4 ∧ l=e ∧ n=l+e)

theorem criterion (l e n : Nat) (q : test «rabbi-abba» l e n) :
    n=8 ∧ n≠4 ∧ e<n := by
  simp [test] at * <;> grind

theorem boundary (l e n x : Nat) (q : test «rabbi-abba» l e n) (h : e+x=12) :
    x=n ∧ l+12=2*n := by
  simp [test] at * <;> grind

end Talmud.SabbathCountAlignment
