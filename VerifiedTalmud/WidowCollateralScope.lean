import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 21a:5. Rabbi Yehuda protects widows without a means test. Rabbi Shimon distinguishes need for repeated return.
MODEL: Count widows covered by the restriction for otherwise eligible collateral. Separate the two financial classes used here.
-/
namespace Talmud.WidowCollateralScope
open Catalog

def test (v : Person) (poor wealthy excluded : Nat) := (v=«rabbi-yehudah-b-ilai» ∧ excluded=poor+wealthy) ∨ (v=«shimon-bar-yochai» ∧ excluded=poor)

theorem criterion (p w a b : Nat) (h : test «rabbi-yehudah-b-ilai» p w a) (k : test «shimon-bar-yochai» p w b) :
    a-b=w ∧ (a=b ↔ w=0) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (p w a b x : Nat) (h : test «rabbi-yehudah-b-ilai» p w a) (k : test «shimon-bar-yochai» p w b) (z : x≤w) :
    test «rabbi-yehudah-b-ilai» (p+x) (w-x) a ∧ test «shimon-bar-yochai» (p+x) (w-x) (b+x) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.WidowCollateralScope
