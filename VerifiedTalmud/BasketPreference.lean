import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 144a:2-4. The Gemara tests two readings of volitional liquid and cites Rabbi Yehuda’s agreement concerning olives and grapes on Shabbat.
MODEL: Separate the agreed Sabbath restriction from the preceding impurity inference. Compare against a hypothetical screen requiring positive preference.
-/
namespace Talmud.BasketPreference
open Catalog

def test (v : Person) (wanted neutral rejected total : Nat) := v=«rabbi-yehudah-b-ilai» ∧ wanted+neutral+rejected=total

theorem criterion (w n r t : Nat) (h : test «rabbi-yehudah-b-ilai» w n r t) :
    t-w=n+r ∧ (t=w ↔ n=0 ∧ r=0) := by
  simp [test] at * <;> grind

theorem boundary (w n r t k : Nat) (h : test «rabbi-yehudah-b-ilai» w n r t) :
    test «rabbi-yehudah-b-ilai» w (n-k) (r+k) t ↔ k≤n := by
  simp [test] at * <;> grind

end Talmud.BasketPreference
