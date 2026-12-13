import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 21a:4-5. The proposed readings contrast two complete measures with Rabbi Elazar son of Rabbi Shimon’s paired majority.
MODEL: Use equal integral scales and treat the majority reading as a numerical threshold only.
-/
namespace Talmud.PairedExtent
open Catalog

def test (v : Person) (n a b : Nat) := v=«rabbi-elazar-b-shimon» ∧ n<2*a ∧ n<2*b ∧ a≤n ∧ b≤n

theorem remainder (n a b : Nat) (h : test «rabbi-elazar-b-shimon» n a b) :
    (n-a)+(n-b)<n := by
  simp [test] at * <;> omega

theorem witness (n : Nat) :
    test «rabbi-elazar-b-shimon» n (n-1) (n-1) ↔ 2<n := by
  simp [test] at * <;> omega

end Talmud.PairedExtent
