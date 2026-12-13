import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 91a:4-7. The Gemara rejects a sub-dinar reading because Rabbi Shimon and the first tanna both say a dinar.
MODEL: Keep assets eligible and fix an arbitrary positive number of ticks per dinar. Model only the rejected quantitative distinction.
-/
namespace Talmud.SurplusReversal
open Catalog

def test (v : Person) (unit surplus : Nat) := v=«shimon-bar-yochai» ∧ unit≤surplus

theorem reversal (u s : Nat) :
    (0<s ∧ ¬test «shimon-bar-yochai» u s) ↔ 1≤s ∧ s+1≤u := by
  simp [test] at * <;> omega

theorem whole (u s : Nat) (h : u>0) (k : s=0 ∨ u≤s) :
    test «shimon-bar-yochai» u s ↔ s>0 := by
  simp [test] at * <;> omega

end Talmud.SurplusReversal
