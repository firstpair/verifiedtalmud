import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 31a:12-13. Rabban Shimon ben Gamliel objects to excluding evidence first found after the thirty-day deadline.
MODEL: Compare his objection with the strict deadline for genuinely newly found proof. Count days from notice, taking day thirty as included. Do not extend to withheld documents.
-/
namespace Talmud.DiscoveryDeadline
open Catalog

def test (v : Person) (r : Prop) (n d : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (n≤d ∧ (r ∨ d≤n+30))

theorem criterion (n d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» True n d ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False n d ↔ 30<d-n := by
  simp [test] at * <;> grind

theorem boundary (n d k : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» False n d) :
    test «rabban-shimon-b-gamliel-(ii)» False n (d+k) ↔ k≤30-(d-n) := by
  simp [test] at * <;> grind

end Talmud.DiscoveryDeadline
