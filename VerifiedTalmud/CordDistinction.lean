import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 18:3:1. Rabbi Yose includes a second act in addition to tying.
MODEL: Compare textual scope only. Count completed records involving just the first act or both, without practical guidance.
-/
namespace Talmud.CordDistinction
open Catalog

def test (v : Person) (first both allowed : Nat) := v=«rabbi-yose-b-chalafta» ∧ allowed=first+both

theorem gap (a b c : Nat) (h : test «rabbi-yose-b-chalafta» a b c) :
    c-a=b ∧ (c>a ↔ b>0) := by
  simp [test] at * <;> omega

theorem refine (a b c k : Nat) (h : test «rabbi-yose-b-chalafta» a b c) :
    test «rabbi-yose-b-chalafta» (a+k) (b-k) c ↔ k≤b := by
  simp [test] at * <;> omega

end Talmud.CordDistinction
