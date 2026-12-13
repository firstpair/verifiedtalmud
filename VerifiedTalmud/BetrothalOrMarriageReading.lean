import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:3:2. Rabbi Shimon’s paired position reads the analogy as marriage rather than betrothal.
MODEL: Compare the two stages of the cited analogy only, not all terumah restrictions.
-/
namespace Talmud.BetrothalOrMarriageReading
open Catalog

def test (v : Person) (b m t : Nat) := v=«shimon-bar-yochai» ∧ (b≤m ∧ m≤t)

theorem criterion (b m t : Nat) (h : b≤m) :
    b≤t ∧ ¬test «shimon-bar-yochai» b m t ↔ b≤t ∧ t<m := by
  simp [test] at * <;> grind

theorem boundary (b m : Nat) (q : b≤m) :
    (∀ t, b≤t → test «shimon-bar-yochai» b m t) ↔ b=m := by
  constructor
  · intro h
    have x := h b (Nat.le_refl _)
    simp [test] at x
    omega
  · simp [test] <;> grind

end Talmud.BetrothalOrMarriageReading
