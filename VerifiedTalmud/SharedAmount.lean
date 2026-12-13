import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 31a:4-5. Rabbi Shimon ben Elazar locates the disagreement about one hundred and two hundred within a single pair of witnesses.
MODEL: For two complete groups generalize the common amount to the greatest integral lower bound. No aggregation of separate loans.
-/
namespace Talmud.SharedAmount
open Catalog

def test (v : Person) (a b credit : Nat) := v=«rabbi-shimon-b-elazar» ∧ credit≤a ∧ credit≤b

theorem maximal (a b c : Nat) :
    (test «rabbi-shimon-b-elazar» a b c ∧ ¬test «rabbi-shimon-b-elazar» a b (c+1)) ↔ c=min a b := by
  simp [test] at * <;> omega

theorem third (a b c : Nat) :
    min (min a b) c=min a b ↔ test «rabbi-shimon-b-elazar» c c (min a b) := by
  simp [test] at * <;> omega

theorem correction (a b c k : Nat) (h : test «rabbi-shimon-b-elazar» a b c) (p : ¬test «rabbi-shimon-b-elazar» a b (c+1)) :
    test «rabbi-shimon-b-elazar» (a-k) (b-k) (c-k) ∧ ¬test «rabbi-shimon-b-elazar» (a-k) (b-k) (c-k+1) := by
  simp [test] at * <;> omega

end Talmud.SharedAmount
