import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:7:2. The exposition of Rabbi Meir’s measure-for-measure teaching includes small coins accumulating to a large account.
MODEL: Use the accounting image alone. Let x and y be prior and additional collections of positive units, t a threshold reached first across these two blocks. No monetary valuation of individual events is asserted.
-/
namespace Talmud.SmallCoinReckoning
open Catalog

def test (v : Person) (x y t : Nat) := v=«rabbi-meir» ∧ (x<t ∧ 0<x ∧ 0<y ∧ t≤x+y)

theorem criterion (x y t : Nat) (q : test «rabbi-meir» x y t) :
    0<t-x ∧ t-x≤y ∧ (t-x)+(x+y-t)=y := by
  simp [test] at * <;> grind

theorem boundary (x y t : Nat) (q : test «rabbi-meir» x y t) :
    test «rabbi-meir» y x t ↔ y<t := by
  simp [test] at * <;> grind

end Talmud.SmallCoinReckoning
