import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 5b:1-2. The challenge reads the plural as four strings from two per twist.
MODEL: Count a minimum pair of twists per instance and two strings each. This models the word’s numerical use alone.
-/
namespace Talmud.FringeThreadCount
open Catalog

def minimum (instances twists strings : Nat) := twists=2*instances ∧ strings=2*twists

theorem criterion (i t s : Nat) (h : minimum i t s) :
    s=4*i ∧ (s=4 ↔ i=1) := by
  simp [minimum] at * <;> grind

theorem boundary (i t s k : Nat) (h : minimum i t s) :
    minimum (i+k) (t+2*k) (s+4*k) ∧ ¬minimum (i+k+1) (t+2*k) (s+4*k) := by
  simp [minimum] at * <;> grind

end Talmud.FringeThreadCount
