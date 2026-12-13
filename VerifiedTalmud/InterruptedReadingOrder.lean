import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:2:2-3. The distinction between pauses and transposition is illustrated by interrupted entry in Haggai’s account.
MODEL: Model three successive required portions each read once. Regard a time gap as a pause rather than a missing portion.
-/
namespace Talmud.InterruptedReadingOrder
open Catalog

def test (v : Person) (first middle last : Nat) := v=«rabbi-haggai» ∧ first<middle ∧ middle<last

theorem criterion (a b c : Nat) (_h : test «rabbi-haggai» a b c) (k : Nat) :
    test «rabbi-haggai» a (b+k) c ↔ k<c-b := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (_h : test «rabbi-haggai» a b c) (k : Nat) :
    test «rabbi-haggai» a (b+k) (c+k) ∧ ¬test «rabbi-haggai» a (c+k) (b+k) := by
  simp [test] at * <;> grind

end Talmud.InterruptedReadingOrder
