import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 63b:11-13. Abaye proposes consolidating rights in one resident. The neighbors distinguish actual residence.
MODEL: Start with one share per resident. Count distinct nonrecipient relinquishments only. No endorsement of the proposal.
-/
namespace Talmud.AlleyConsolidation
open Catalog

def test (v : Person) (residents grants : Nat) := v=«abaye» ∧ grants+1=residents

theorem objection (r g : Nat) (h : test «abaye» r g) :
    1<r ↔ 0<g := by
  simp [test] at * <;> omega

theorem rigidity (r g a b : Nat) (h : test «abaye» r g) :
    test «abaye» (r+a) (g+b) ↔ a=b := by
  simp [test] at * <;> omega

end Talmud.AlleyConsolidation
