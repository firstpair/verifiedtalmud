import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 12a:2. Rabban Shimon ben Gamliel locates the schools’ dispute over needing both a post and beam or either.
MODEL: Compare reported permissions above four through ten cubits and common exemption below four. Leave exactly four and larger widths unclassified.
-/
namespace Talmud.AlleyDevicesComparison
open Catalog

def test (v : Person) (p b x : Prop) (n : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (n<4 ∨ 4<n ∧ n≤10 ∧ (p ∨ b) ∧ (x → p ∧ b))

theorem criterion (p b : Prop) (n : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» p b False n ∧ ¬test «rabban-shimon-b-gamliel-(ii)» p b True n ↔ 4<n ∧ n≤10 ∧ (p ↔ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (p x : Prop) (n : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» p True x n ∧ ¬test «rabban-shimon-b-gamliel-(ii)» p False x n ↔ 4<n ∧ n≤10 ∧ (p ↔ x) := by
  simp [test] at * <;> grind

end Talmud.AlleyDevicesComparison
