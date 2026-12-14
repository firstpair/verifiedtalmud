import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 63b:11. Rabbi Yose restricts the fixed-hour objection to sunrise itself.
MODEL: Represent sunrise by an instant in discrete time. Consider only this established pattern without actual new findings. Test whether a closed interval avoids the restricted instant.
-/
namespace Talmud.SunriseOnlyInterval
open Catalog

def test (v : Person) (s a b : Nat) := v=«rabbi-yose-b-chalafta» ∧ (a≤b ∧ (b<s ∨ s<a))

theorem criterion (s a b c : Nat) (h : a≤b) (q : b≤c) :
    test «rabbi-yose-b-chalafta» s a c ↔ test «rabbi-yose-b-chalafta» s a b ∧ test «rabbi-yose-b-chalafta» s b c := by
  simp [test] at * <;> grind

theorem boundary (s a b : Nat) (h : a<s) (q : s<b) :
    test «rabbi-yose-b-chalafta» s a a ∧ test «rabbi-yose-b-chalafta» s b b ∧ ¬test «rabbi-yose-b-chalafta» s a b := by
  simp [test] at * <;> grind

end Talmud.SunriseOnlyInterval
