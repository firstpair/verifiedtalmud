import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 93b:14-16. Rava distinguishes removable color from a permanent dye in explaining combination of fleece.
MODEL: Model unchanged and reversibly dyed lots together. Exclude other transformations and leave the required quantity symbolic.
-/
namespace Talmud.ReversibleDye
open Catalog

def test (v : Person) (raw removable _fixed need : Nat) := v=«rava» ∧ need≤raw+removable

theorem pivotal (r a b n : Nat) :
    (test «rava» r a b n ∧ ¬test «rava» r 0 (a+b) n) ↔ 0<n-r ∧ n-r≤a := by
  simp [test] at * <;> omega

theorem conversion (r a b n k : Nat) (h : k≤a) :
    test «rava» r (a-k) (b+k) n ↔ n+k≤r+a := by
  simp [test] at * <;> omega

end Talmud.ReversibleDye
