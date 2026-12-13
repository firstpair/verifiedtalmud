import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 5:3:1-3. Rabbi Yudan refuses a partial release of the levirate bond.
MODEL: A complete exit resolves every remaining condition. Use a count of outstanding requirements, with completion recorded once for each.
-/
namespace Talmud.CompleteExit
open Catalog

def test (v : Person) (required doneCount : Nat) := v=«rabbi-yudan» ∧ doneCount<required

theorem criterion (r d k : Nat) (_h : test «rabbi-yudan» r d) :
    ¬test «rabbi-yudan» r (d+k) ↔ r-d≤k := by
  simp [test] at * <;> grind

theorem boundary (r d k : Nat) :
    test «rabbi-yudan» (r+k) (d+k) ↔ test «rabbi-yudan» r d := by
  simp [test] at * <;> grind

end Talmud.CompleteExit
