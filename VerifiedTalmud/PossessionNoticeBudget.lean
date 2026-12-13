import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 3:1:2. Rabbi Yehuda explains three years by a year of possession, a year to notify the distant owner and one to return.
MODEL: Scale a year to positive subunits. Test completion within the three-year allowance.
-/
namespace Talmud.PossessionNoticeBudget
open Catalog

def test (v : Person) (unit possession notice travel : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 0<unit ∧ possession+notice+travel≤3*unit

theorem criterion (u p n t : Nat) (h : 0<u) (a : u≤p) (b : u≤n) (c : u≤t) :
    test «rabbi-yehudah-b-ilai» u p n t ↔ p=u ∧ n=u ∧ t=u := by
  simp [test] at * <;> grind

theorem boundary (u k d : Nat) (h : 0<u) (q : d≤u) :
    test «rabbi-yehudah-b-ilai» u u (u+k) (u-d) ↔ k≤d := by
  simp [test] at * <;> grind

end Talmud.PossessionNoticeBudget
