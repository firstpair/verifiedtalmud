import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:1:3. Rabbi Meir counts thirteen distinctions, Rabbi Yose twelve at the gathering in Rimmon.
MODEL: Represent two finite lists by the number of shared entries and each side’s exclusive entries. No subset relation is assumed.
-/
namespace Talmud.RimmonCounts
open Catalog

def test (v : Person) (common extra : Nat) := v=«rabbi-meir» ∧ common+extra=13 ∨ v=«rabbi-yose-b-chalafta» ∧ common+extra=12

theorem criterion (c a b : Nat) (h : test «rabbi-meir» c a) (k : test «rabbi-yose-b-chalafta» c b) :
    a=b+1 ∧ (a=1 ↔ c=12) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (c a b : Nat) (h : test «rabbi-meir» c a) (k : test «rabbi-yose-b-chalafta» c b) :
    a+b=2*b+1 ∧ (b>0 → a+b≥3) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.RimmonCounts
