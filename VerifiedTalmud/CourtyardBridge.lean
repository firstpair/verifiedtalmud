import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 46b:12. Rabbi Shimon permits each outer courtyard with the middle but forbids the outer pair together.
MODEL: Index the three courtyards by zero through two. Include access to one’s own courtyard.
-/
namespace Talmud.CourtyardBridge
open Catalog

def test (v : Person) (a b : Nat) := v=«shimon-bar-yochai» ∧ a≤2 ∧ b≤2 ∧ a≤b+1 ∧ b≤a+1

theorem bridge (a b c : Nat) (h : test «shimon-bar-yochai» a b) (k : test «shimon-bar-yochai» b c) (p : ¬test «shimon-bar-yochai» a c) :
    b=1 ∧ a+c=2 ∧ a≠c := by
  simp [test] at * <;> omega

theorem unique (b : Nat) :
    (∀ a, a≤2 → test «shimon-bar-yochai» a b) ↔ b=1 := by
  constructor
  · intro h; have x:=h 0 (by decide); have y:=h 2 (by decide); simp [test] at *; omega
  · intro k a h; simp [test]; omega

end Talmud.CourtyardBridge
