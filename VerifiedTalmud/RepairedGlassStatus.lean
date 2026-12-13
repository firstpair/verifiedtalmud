import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 15b:8. Rabbi Meir follows the supporting material of a sealed glass vessel while the Sages purify it.
MODEL: Count otherwise comparable perforated vessels before and after the specified repair. Track the number treated as impure under this rule.
-/
namespace Talmud.RepairedGlassStatus
open Catalog

def test (v : Person) (unsealed repaired total impure : Nat) := v=«rabbi-meir» ∧ total=unsealed+repaired ∧ impure=repaired

theorem criterion (u r t m : Nat) (h : test «rabbi-meir» u r t m) :
    t-m=u ∧ (m>0 ↔ u<t) := by
  simp [test] at * <;> grind

theorem boundary (u r t m k : Nat) (h : test «rabbi-meir» u r t m) :
    test «rabbi-meir» (u-k) (r+k) t (m+k) ↔ k≤u := by
  simp [test] at * <;> grind

end Talmud.RepairedGlassStatus
