import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 26b:2-4. Rava distinguishes collective language from a chain in which each prohibition depends on its predecessor.
MODEL: Use zero-based indices below n. A valid release at i frees j when the vow is collective or the position follows the released link, inclusively.
-/
namespace Talmud.LinkedVowSuffix
open Catalog

def test (v : Person) (c : Prop) (n i j : Nat) := v=«rava» ∧ (i<n ∧ j<n ∧ (c ∨ i≤j))

theorem criterion (n i j : Nat) :
    test «rava» True n i j ∧ ¬test «rava» False n i j ↔ j<i ∧ i<n := by
  simp [test] at * <;> grind

theorem boundary (n i j k : Nat) (h : test «rava» False n i j) (q : test «rava» False n j k) :
    test «rava» False n i k ∧ (test «rava» False n k i ↔ i=k) := by
  simp [test] at * <;> grind

end Talmud.LinkedVowSuffix
