import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 2:8:2. Rabbi Isaac assigns special responsibility to the later arrival beside a sleeping person.
MODEL: Compare two distinct arrivals with continuous sleep. Ties are outside this priority rule. Use the bare name without a patronymic.
-/
namespace Talmud.SleepingPriority
open Catalog

def test (v : Person) (own other : Nat) := v=«rabbi-yitzhak» ∧ other<own

theorem unique (a b : Nat) (h : a≠b) :
    (test «rabbi-yitzhak» a b ∨ test «rabbi-yitzhak» b a) ∧ ¬(test «rabbi-yitzhak» a b ∧ test «rabbi-yitzhak» b a) := by
  simp [test] at * <;> omega

theorem reverse (a b n : Nat) (h : test «rabbi-yitzhak» a b) :
    test «rabbi-yitzhak» (b+n) a ↔ a-b<n := by
  simp [test] at * <;> omega

end Talmud.SleepingPriority
