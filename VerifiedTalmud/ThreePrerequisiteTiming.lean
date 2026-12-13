import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 19b:2. Rabbi Shimon lists three independent prerequisites.
MODEL: Use completion times and require all three completed by a proposed point, without assuming an order among them.
-/
namespace Talmud.ThreePrerequisiteTiming
open Catalog

def test (v : Person) (a b c t : Nat) := v=«shimon-bar-yochai» ∧ (a≤t ∧ b≤t ∧ c≤t)

theorem criterion (a b c t : Nat) :
    test «shimon-bar-yochai» a b c t ↔ max a (max b c)≤t := by
  simp [test] at * <;> omega

theorem boundary (a b c t : Nat) (q : test «shimon-bar-yochai» a b c t) (k : 0<t) :
    ¬test «shimon-bar-yochai» a b c (t-1) ↔ a=t ∨ b=t ∨ c=t := by
  simp [test] at * <;> grind

end Talmud.ThreePrerequisiteTiming
