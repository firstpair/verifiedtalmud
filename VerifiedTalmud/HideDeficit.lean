import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 118a:2-4. In the version attributed to Rava the hide serves as a handle but cannot complete the flesh measure.
MODEL: Contrast flesh-only quantity with physical bulk, conditional on that attribution. Assume aligned contact.
-/
namespace Talmud.HideDeficit
open Catalog

def test (v : Person) (unit meat : Nat) := v=«rava» ∧ unit≤meat

theorem contrast (u m h : Nat) :
    (test «rava» u (m+h) ∧ ¬test «rava» u m) ↔ 0<u-m ∧ u-m≤h := by
  simp [test] at * <;> omega

theorem replace (u m h k : Nat) (p : ¬test «rava» u m) (q : k≤h) (r : test «rava» u (m+k)) :
    0<k ∧ test «rava» u (m+h) := by
  simp [test] at * <;> omega

end Talmud.HideDeficit
