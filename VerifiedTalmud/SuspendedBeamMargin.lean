import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 9a:1. The first limit is strictly under three. Rabban Shimon ben Gamliel allows strictly under four.
MODEL: Measure gaps and reductions in whole handbreadths and test only replacement on this ground.
-/
namespace Talmud.SuspendedBeamMargin
open Catalog

def test (v : Person) (first : Prop) (gap reduction : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (first ∧ gap-reduction<3 ∨ ¬first ∧ gap-reduction<4)

theorem criterion (g r : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False g r ∧ ¬test «rabban-shimon-b-gamliel-(ii)» True g r ↔ g=r+3 := by
  simp [test] at * <;> grind

theorem boundary (g r : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» True g (r+1) ↔ test «rabban-shimon-b-gamliel-(ii)» False g r := by
  simp [test] at * <;> grind

end Talmud.SuspendedBeamMargin
