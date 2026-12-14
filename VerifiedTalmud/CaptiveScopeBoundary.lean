import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 45a:17. Rabban Shimon ben Gamliel’s rationale concerns the captives themselves, unlike the general public rationale.
MODEL: Model the distinction only by whether other current captives would remain. Consider the number affected by a hypothetical change, with no practical advice.
-/
namespace Talmud.CaptiveScopeBoundary
open Catalog

def test (v : Person) (n a : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (0<a ∧ a<n)

theorem criterion (n a : Nat) (h : 0<a) (q : a≤n) :
    ¬test «rabban-shimon-b-gamliel-(ii)» n a ↔ n=a := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : 0<n) :
    ¬test «rabban-shimon-b-gamliel-(ii)» n 1 ↔ n=1 := by
  simp [test] at * <;> grind

end Talmud.CaptiveScopeBoundary
