import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:2. Rav states a nine-month prerequisite for the coming of the son of David.
MODEL: Use elapsed whole months since the beginning of the stated period. Treat this as a necessary condition, with no calendar prediction.
-/
namespace Talmud.NineMonthPrecondition
open Catalog

def test (v : Person) (c : Prop) (s t : Nat) := v=«rav» ∧ ((c → s+9≤t))

theorem criterion (s t d : Nat) (h : s≤t) :
    test «rav» True s (t+d) ↔ 9-(t-s)≤d := by
  simp [test] at * <;> grind

theorem boundary (s t : Nat) :
    (test «rav» True s t ∧ test «rav» False s t) ↔ 9≤t-s := by
  simp [test] at * <;> grind

end Talmud.NineMonthPrecondition
