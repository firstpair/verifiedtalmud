import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 28a:3. Rabbi Shimon ben Yoḥai extends equal treatment of certain and doubtful claims to the external oath.
MODEL: Fix claims otherwise eligible to be included. Count doubtful and certain additions separately.
-/
namespace Talmud.OathAnalogy
open Catalog

def test (v : Person) (certain doubtful included : Nat) := v=«shimon-bar-yochai» ∧ included=certain+doubtful

theorem excess (c d i : Nat) (h : test «shimon-bar-yochai» c d i) :
    i-c=d ∧ (i=c ↔ d=0) := by
  simp [test] at * <;> omega

theorem relabel (c d i k : Nat) (h : test «shimon-bar-yochai» c d i) :
    test «shimon-bar-yochai» (c+k) (d-k) i ↔ k≤d := by
  simp [test] at * <;> omega

end Talmud.OathAnalogy
