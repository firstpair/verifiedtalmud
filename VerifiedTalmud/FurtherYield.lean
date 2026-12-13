import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 83a:1-2. Rabbi Yehuda preserves the produce of produce until expressly waived in perpetuity.
MODEL: Compare the three nested declarations during life. Sum first and further yields in common units.
-/
namespace Talmud.FurtherYield
open Catalog

def test (v : Person) (first further : Nat) (waiveFirst waiveAll : Bool) := if v=«rabbi-yehudah-b-ilai» then (if waiveFirst then 0 else first)+(if waiveAll then 0 else further) else 0

theorem strict (a b : Nat) :
    (test «rabbi-yehudah-b-ilai» a b false false>test «rabbi-yehudah-b-ilai» a b true false ∧ test «rabbi-yehudah-b-ilai» a b true false>test «rabbi-yehudah-b-ilai» a b true true) ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> omega

theorem inversion (a b x y : Nat) (p : test «rabbi-yehudah-b-ilai» a b false false=x) (q : test «rabbi-yehudah-b-ilai» a b true false=y) :
    y≤x ∧ a=x-y ∧ b=y := by
  simp [test] at * <;> omega

end Talmud.FurtherYield
